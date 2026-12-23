/-
The values at the members classify the cocones at a family of small marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Product
import Canon.Bridge.Proofs.FactorizationHomology.Families.Subfamily
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.SeenVariables
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDirected
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedGerms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTupleCocones

/-!
# The colimit at a family of small marked surfaces

* `FamPseudoOn.markedCocone m`: the cocone at a family with the values at the members as
  coordinates.
* `FamPseudoOn.exists_factor_marked`, `FamPseudoOn.existsUnique_marked`: at a family of small
  marked surfaces, cocones that see some members factor through it by functors of these members,
  with unique comparisons.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- A functor of the members with the property, after the projection to them, is a functor of
these members. -/
theorem isMultiOn_comap_comp {A : PrOp.Fam.{w} k} {E : Pr.{w, w, w + 1} k} {p : Fin A.1 → Prop}
    [DecidableEq {i // p i}] (G : (∀ i : {i // p i}, A.cat i.1) ⥤ E.carrier)
    (hG : IsCocontinuousMultilinear k G) :
    IsMultiOn p (Pi.comap (fun i => A.cat i) (Subtype.val (p := p)) ⋙ G) := by
  classical
  let α : Fin A.1 → Option (Fin 1) := fun i => if p i then some 0 else none
  have hα : ∀ i (j : Fin 1), α i = some j ↔ p i := fun i j => by
    obtain rfl := Subsingleton.elim j 0
    by_cases hi : p i <;> simp [α, hi]
  have key : ∀ j : Fin 1, ∃ G' : (∀ i : {i : Fin A.1 // α i = some j}, A.cat i.1) ⥤ E.carrier,
      IsCocontinuousMultilinear k G' ∧ Nonempty (Pi.comap (fun i => A.cat i) Subtype.val ⋙ G' ≅
        Pi.comap (fun i => A.cat i) (Subtype.val (p := p)) ⋙ G) := fun j =>
    exists_iso_functor.transport_prop (funext fun i => propext (hα i j).symm)
      ⟨G, hG, ⟨Iso.refl _⟩⟩
  choose G' hG' e using key
  exact ⟨Hom.mk' (Y := single E) α G' hG', fun i => hα i 0, e 0⟩

/-- A functor of some members is one of their product. -/
theorem exists_multi_of_isMultiOn {A : PrOp.Fam.{w} k} {E : Pr.{w, w, w + 1} k}
    {p : Fin A.1 → Prop} [DecidableEq {i // p i}] {Φ : A.total ⥤ E.carrier} (h : IsMultiOn p Φ) :
    ∃ G : (∀ i : {i // p i}, A.cat i.1) ⥤ E.carrier, IsCocontinuousMultilinear k G ∧
      Nonempty (Pi.comap (fun i => A.cat i) (Subtype.val (p := p)) ⋙ G ≅ Φ) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h
  obtain ⟨G, hG, hGeq⟩ := exists_coord g rfl (0 : Fin 1)
  have hs : (fun i => Hom.index g i = some (0 : Fin 1)) = p := funext fun i => propext (hg i)
  exact exists_iso_functor.transport_prop hs ⟨G, hG, ⟨eqToIso hGeq.symm ≪≫ e⟩⟩

namespace FamPseudoOn

variable {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
  {X : coveringClass.{w + 1}.Wide} (m : ∀ j, V.MarkedMember (memberSurface X j))

/-- The values at the members. -/
abbrev markedValues : PrOp.Fam.{w} k :=
  PrOp.Fam.of fun j => (m j).value

/-- The cocone at a family with the values at the members as coordinates. -/
def markedCocone : V.diskFunctor.PathCocone X (markedValues m).total :=
  DiskFunctor.PathCocone.pi fun j => (m j).lift.precomp (inertTo X j)

/-- The members that a member of a family over `X` is sent to have the property. -/
abbrev coveredProp {D : coveringClass.{w + 1}.Wide} (f : D ⟶ X) (p : Fin X.fam.1 → Prop)
    (i : Fin D.fam.1) : Prop :=
  ∃ l, OperadicNerve.Fam.Hom.index f.1 i = some l ∧ p l

variable [∀ j, Small.{w} (memberSurface X j).marked.surface] (hV : V.HasMarkedProjections)

/-- The diagram cocones of the members. -/
abbrev memberColim (j : Fin X.fam.1) :=
  ((m j).chart).σ

/-- The leg at a tuple is the product of the legs of the members. -/
def markedLeg (t : ∀ j, MemberDiscs X j) :
    (markedCocone m).cocone.leg (tupleObj (e := memberCopies X) t) (tupleIncl t) ≅
      legPi (memberColim m) t :=
  NatIso.ofComponents (fun x => Pi.isoMk fun j => (memberLeg hV (m j) t).app x)
    fun u => funext fun j => (memberLeg hV (m j) t).hom.naturality u

theorem markedLeg_natural {t l : ∀ j, MemberDiscs X j} (f : ∀ j, t j ⟶ l j)
    (x : (V.obj (tupleObj (e := memberCopies X) t)).total) :
    ((markedCocone m).cocone.cell (tupleMap f) _ _ (tupleMap_incl f)).hom.app x ≫
        (markedLeg m hV l).hom.app _ ≫
          (legPi (memberColim m) l).map ((tupleShift hV f).hom.app x) =
      (markedLeg m hV t).hom.app x ≫
        fun j => (natIso (memberColim m j) (f j)).inv.app (x j) :=
  funext fun j => memberLeg_natural hV (m j) f x

variable {p : Fin X.fam.1 → Prop} {E : Pr.{w, w, w + 1} k}

/-- The projection to the values at the members with the property. -/
abbrev seenValues (p : Fin X.fam.1 → Prop) :
    (markedValues m).total ⥤ ∀ i : {i // p i}, (m i.1).vertex.carrier :=
  Pi.comap (fun j => (m j).vertex.carrier) Subtype.val

include hV in
/-- Cocones on strict factorisations that see some members factor through the values at these
members. -/
theorem exists_factor_markedCocone (H : V.diskFunctor.SliceCocone X E.carrier)
    (hH : ∀ (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion) (f : D.1 ⟶ X),
      IsMultiOn (coveredProp f p) (H.leg D f)) :
    ∃ G : (markedValues m).total ⥤ E.carrier, IsMultiOn p G ∧
      Nonempty (((markedCocone m).postcomp G).cocone ≅ H) := by
  classical
  let c := tupleCocone hV H (E := E)
  have hc : ∀ t, IsMultiOn (A := V.obj (tupleObj (e := memberCopies X) t)) p (c.app t) := fun t =>
    (hH _ (tupleIncl t)).congr fun i =>
      ⟨fun ⟨l, hl, hp⟩ => by
        obtain rfl := Option.some_injective _ ((congrFun (index_tupleIncl t) i).symm.trans hl)
        exact hp, fun hp => ⟨i, congrFun (index_tupleIncl t) i, hp⟩⟩
  obtain ⟨Φ, hΦ, e, he⟩ := MultiCocone.exists_lift_seen (σ := memberColim m)
    (fun j => ((m j).chart).isBicolimit) p c
    (fun i hi t z => (hc t).isCocontinuousLinear_single hi z)
    fun t _ _ u hu => (hc t).isIso_map u hu
  let G := seenValues m p ⋙ Φ
  let R := markedTupleRepresentatives (memberCopies X)
  let e₁ (t : ∀ j, MemberDiscs X j) :
      ((markedCocone m).postcomp G).cocone.leg (tupleObj (e := memberCopies X) t) (tupleIncl t) ≅
        H.leg (tupleObj (e := memberCopies X) t) (tupleIncl t) :=
    Functor.isoWhiskerRight (markedLeg m hV t) G ≪≫ e t
  let i₀ : (R.restriction V.diskFunctor E.carrier).obj ((markedCocone m).postcomp G).cocone ≅
      (R.restriction V.diskFunctor E.carrier).obj H :=
    DiskFunctor.Representatives.Cocone.isoMk e₁ fun {t l} a w => by
      obtain ⟨f, rfl⟩ : ∃ f : ∀ j, t j ⟶ l j, a = tupleMap f := by
        have hle := (markedTuples_le_iff (e := memberCopies X) t l).2 ⟨a, w⟩
        refine ⟨fun j => homOfLE (hle j), ?_⟩
        have := mono_tupleIncl (e := memberCopies X) l
        exact (cancel_mono (tupleIncl (e := memberCopies X) l)).1 (w.trans (tupleMap_incl _).symm)
      ext x
      exact factor_paste G ((tupleShift hV f).app x) ((markedLeg m hV l).app _)
        ((markedLeg m hV t).app x) ((H.cell (tupleMap f) _ _ w).app x) (e l)
        (markedLeg_natural m hV f x) (he f x) (congrArg G.map (funext fun j =>
          ((natIso (memberColim m j) (f j)).inv_hom_id_app (x j))))
  exact ⟨G, isMultiOn_comap_comp (A := markedValues m) Φ hΦ,
    ⟨(R.restriction V.diskFunctor E.carrier).preimageIso i₀⟩⟩
where
  factor_paste {A B C : Type (w + 1)} [Category.{w} A] [Category.{w} B] [Category.{w} C]
      (G : B ⥤ C) {P : A ⥤ B} {L : A ⥤ C} {ax sx : A} {lt at' pt : B} {ht : C}
      (T : ax ≅ sx) (le : lt ≅ P.obj ax) (te : at' ≅ pt) (cH : ht ≅ L.obj ax) (e : P ⋙ G ≅ L)
      {cl : at' ⟶ lt} {ν : pt ⟶ P.obj sx} {ν' : P.obj sx ⟶ pt} {ex : G.obj pt ⟶ ht}
      (h₁ : cl ≫ le.hom ≫ P.map T.hom = te.hom ≫ ν)
      (h₂ : e.hom.app sx ≫ L.map T.inv ≫ cH.inv = G.map ν' ≫ ex)
      (h₃ : G.map (ν ≫ ν') = G.map (𝟙 pt)) :
      (G.map te.hom ≫ ex) ≫ cH.hom = (G.map cl ≫ 𝟙 _) ≫ G.map le.hom ≫ e.hom.app ax := by
    have hn : G.map (P.map T.inv) ≫ e.hom.app ax = e.hom.app sx ≫ L.map T.inv :=
      e.hom.naturality T.inv
    have hx : ex = G.map (ν ≫ P.map T.inv) ≫ e.hom.app ax ≫ cH.inv := by
      rw [G.map_comp, Category.assoc, reassoc_of% hn, h₂, ← G.map_comp_assoc, h₃, G.map_id,
        Category.id_comp]
    have h' : te.hom ≫ ν ≫ P.map T.inv = cl ≫ le.hom := by
      rw [← reassoc_of% h₁, ← P.map_comp, T.hom_inv_id, P.map_id, Category.comp_id]
    simp only [hx, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← G.map_comp_assoc, h']

include hV in
/-- Cocones that see some members factor through the values at these members. -/
theorem exists_factor_marked (H : V.diskFunctor.PathCocone X E.carrier)
    (hH : ∀ (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion) (f : D.1 ⟶ X),
      IsMultiOn (coveredProp f p) (H.cocone.leg D f)) :
    ∃ G : (markedValues m).total ⥤ E.carrier, IsMultiOn p G ∧
      Nonempty ((markedCocone m).postcomp G ≅ H) :=
  let ⟨G, hG, ⟨i⟩⟩ := exists_factor_markedCocone m hV H.cocone hH
  ⟨G, hG, ⟨V.pathCoconeIso i⟩⟩

include hV in
/-- A morphism of the cocones of two functors of the seen members comes from exactly one
transformation. -/
theorem existsUnique_markedHom {G G' : (markedValues m).total ⥤ E.carrier} (hG : IsMultiOn p G)
    (hG' : IsMultiOn p G')
    (u : ((markedCocone m).postcomp G).cocone ⟶ ((markedCocone m).postcomp G').cocone) :
    ∃! θ : G ⟶ G', ∀ D f x,
      θ.app (((markedCocone m).cocone.leg D f).obj x) = (u.app D f).app x := by
  classical
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_multi_of_isMultiOn (A := markedValues m) hG
  obtain ⟨Φ', hΦ', ⟨i'⟩⟩ := exists_multi_of_isMultiOn (A := markedValues m) hG'
  let R := markedTupleRepresentatives (memberCopies X)
  let P := seenValues m p
  have : P.Full := full_comap Subtype.val_injective
  have hP : Function.Surjective P.obj :=
    surjective_comap Subtype.val_injective fun j => nonempty_carrier (m j).value
  let le (t : ∀ j, MemberDiscs X j) := markedLeg m hV t
  let ρ (t : ∀ j, MemberDiscs X j) : legPi (memberColim m) t ⋙ G ⟶ legPi (memberColim m) t ⋙ G' :=
    Functor.whiskerRight (le t).inv G ≫
      u.app (tupleObj (e := memberCopies X) t) (tupleIncl t) ≫
        Functor.whiskerRight (le t).hom G'
  let θ₀ (t : ∀ j, MemberDiscs X j) :
      legPiSeen p (memberColim m) t ⋙ Φ ⟶ legPiSeen p (memberColim m) t ⋙ Φ' :=
    Functor.whiskerLeft (legPi (memberColim m) t) i.hom ≫ ρ t ≫
      Functor.whiskerLeft (legPi (memberColim m) t) i'.inv
  have h0 : ∀ {t l : ∀ j, MemberDiscs X j} (f : ∀ j, t j ⟶ l j) (x),
      (θ₀ l).app ((pushPi (memberDiagram X V) f).obj x) ≫
          (P ⋙ Φ').map (fun j => (natIso (memberColim m j) (f j)).hom.app (x j)) =
        (P ⋙ Φ).map (fun j => (natIso (memberColim m j) (f j)).hom.app (x j)) ≫
          (θ₀ t).app x := fun {t l} f x => by
    refine compat_paste G G' i i' (fun j => (natIso (memberColim m j) (f j)).hom.app (x j))
      (fun j => (natIso (memberColim m j) (f j)).inv.app (x j))
      (funext fun j => (natIso (memberColim m j) (f j)).hom_inv_id_app (x j))
      (funext fun j => (natIso (memberColim m j) (f j)).inv_hom_id_app (x j))
      ((tupleShift hV f).app x) ((le l).app _) ((le t).app x) (markedLeg_natural m hV f x)
      (congr_app (u.comm (tupleMap f) _ _ (tupleMap_incl f)) x)
      ((ρ l).naturality ((tupleShift hV f).inv.app x))
  obtain ⟨η, hη, huniq⟩ := existsUnique_natTrans_of_seen_restrictions (σ := memberColim m)
    (fun j => ((m j).chart).isBicolimit) p hΦ hΦ' θ₀ h0
  let θ : G ⟶ G' := i.inv ≫ Functor.whiskerLeft P η ≫ i'.hom
  let w : ((markedCocone m).postcomp G).cocone ⟶ ((markedCocone m).postcomp G').cocone :=
    ⟨fun D f => Functor.whiskerLeft ((markedCocone m).cocone.leg D f) θ, fun {D D'} a f' f h =>
      NatTrans.ext <| funext fun x => (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        ((θ.naturality _).symm.trans (congrArg (· ≫ _) (Category.comp_id _).symm))⟩
  have hw : w = u := (R.restriction V.diskFunctor E.carrier).map_injective <|
    DiskFunctor.Representatives.Cocone.hom_ext fun t => NatTrans.ext <| funext fun x =>
      app_paste G G' i i' η ((le t).app x) (hη t x)
  refine ⟨θ, fun D f x => congrArg (fun v :
    ((markedCocone m).postcomp G).cocone ⟶ ((markedCocone m).postcomp G').cocone =>
      (v.app D f).app x) hw, fun θ' hθ' => ?_⟩
  obtain ⟨η', hη'⟩ := (bijective_whiskerLeft_of_full P hP Φ Φ').2 (i.hom ≫ θ' ≫ i'.inv)
  obtain rfl : η' = η := huniq η' fun t x =>
    (congr_app hη' _).trans (uniq_paste G G' i i' θ' ((le t).app x)
      (hθ' (tupleObj (e := memberCopies X) t) (tupleIncl t) x))
  change θ' = i.inv ≫ Functor.whiskerLeft P η' ≫ i'.hom
  rw [show Functor.whiskerLeft P η' = _ from hη']
  simp
where
  compat_paste {A B B' C : Type (w + 1)} [Category.{w} A] [Category.{w} B] [Category.{w} B']
      [Category.{w} C] (G G' : B ⥤ C) {P : A ⥤ B} {Q : B ⥤ B'} {Φ Φ' : B' ⥤ C} (i : Q ⋙ Φ ≅ G)
      (i' : Q ⋙ Φ' ≅ G') {ax sx : A} {lt at' pt : B} (n : P.obj sx ⟶ pt) (ν : pt ⟶ P.obj sx)
      (hn : n ≫ ν = 𝟙 _) (hνn : ν ≫ n = 𝟙 _) (T : ax ≅ sx) (le : lt ≅ P.obj ax) (te : at' ≅ pt) {cl : at' ⟶ lt}
      (h₁ : cl ≫ le.hom ≫ P.map T.hom = te.hom ≫ ν) {et : G.obj at' ⟶ G'.obj at'}
      {el : G.obj lt ⟶ G'.obj lt} (he : et ≫ G'.map cl ≫ 𝟙 _ = (G.map cl ≫ 𝟙 _) ≫ el)
      {ρs : G.obj (P.obj sx) ⟶ G'.obj (P.obj sx)}
      (hρ : G.map (P.map T.inv) ≫ G.map le.inv ≫ el ≫ G'.map le.hom =
        ρs ≫ G'.map (P.map T.inv)) :
      (i.hom.app _ ≫ ρs ≫ i'.inv.app _) ≫ Φ'.map (Q.map n) =
        Φ.map (Q.map n) ≫ i.hom.app _ ≫ (G.map te.inv ≫ et ≫ G'.map te.hom) ≫ i'.inv.app _ := by
    have h2 : i'.inv.app _ ≫ Φ'.map (Q.map n) = G'.map n ≫ i'.inv.app _ :=
      (i'.inv.naturality n).symm
    have h3 : Φ.map (Q.map n) ≫ i.hom.app _ = i.hom.app _ ≫ G.map n := i.hom.naturality n
    have hb : cl ≫ le.hom ≫ P.map T.hom ≫ n = te.hom ≫ ν ≫ n := by
      rw [reassoc_of% h₁]
    have ha : n ≫ te.inv ≫ cl = P.map T.inv ≫ le.inv := by
      rw [← cancel_mono (le.hom ≫ P.map T.hom)]
      simp only [Category.assoc, h₁, Iso.inv_hom_id_assoc, hn]
      rw [← P.map_comp, T.inv_hom_id, P.map_id]
    have he' : et ≫ G'.map cl = G.map cl ≫ el := by simpa using he
    have hρ' : ρs = G.map (P.map T.inv) ≫ (G.map le.inv ≫ el ≫ G'.map le.hom) ≫
        G'.map (P.map T.hom) := by
      simp only [Category.assoc]
      rw [reassoc_of% hρ, ← G'.map_comp, ← P.map_comp, T.inv_hom_id, P.map_id, G'.map_id,
        Category.comp_id]
    simp only [Category.assoc, h2, reassoc_of% h3]
    congr 1
    rw [hρ']
    simp only [Category.assoc, ← G.map_comp_assoc, ← G'.map_comp_assoc]
    rw [show te.hom = cl ≫ le.hom ≫ P.map T.hom ≫ n from by rw [hb, hνn, Category.comp_id]]
    simp only [G'.map_comp, Category.assoc, reassoc_of% he', ← G.map_comp_assoc, ha]
  app_paste {B B' C : Type (w + 1)} [Category.{w} B] [Category.{w} B']
      [Category.{w} C] (G G' : B ⥤ C) {Q : B ⥤ B'} {Φ Φ' : B' ⥤ C} (i : Q ⋙ Φ ≅ G)
      (i' : Q ⋙ Φ' ≅ G') (η : Φ ⟶ Φ') {a b : B} (te : a ≅ b) {et : G.obj a ⟶ G'.obj a}
      (h : η.app (Q.obj b) = i.hom.app b ≫ (G.map te.inv ≫ et ≫ G'.map te.hom) ≫ i'.inv.app b) :
      i.inv.app a ≫ η.app (Q.obj a) ≫ i'.hom.app a = et := by
    have hn := (i.inv ≫ Functor.whiskerLeft Q η ≫ i'.hom).naturality te.hom
    rw [← cancel_mono (G'.map te.hom)]
    refine hn.symm.trans ?_
    simp [h, ← G.map_comp_assoc]
    exact congrArg (et ≫ ·) (NatIso.naturality_1 i' te.hom)
  uniq_paste {B B' C : Type (w + 1)} [Category.{w} B] [Category.{w} B']
      [Category.{w} C] (G G' : B ⥤ C) {Q : B ⥤ B'} {Φ Φ' : B' ⥤ C} (i : Q ⋙ Φ ≅ G)
      (i' : Q ⋙ Φ' ≅ G') (θ : G ⟶ G') {a b : B} (te : a ≅ b) {et : G.obj a ⟶ G'.obj a}
      (h : θ.app a = et) :
      (i.hom ≫ θ ≫ i'.inv).app b =
        i.hom.app b ≫ (G.map te.inv ≫ et ≫ G'.map te.hom) ≫ i'.inv.app b := by
    simp [← h]

include hV in
/-- The comparisons of two functors of the seen members with isomorphic cocones are unique. -/
theorem existsUnique_marked {G G' : (markedValues m).total ⥤ E.carrier} (hG : IsMultiOn p G)
    (hG' : IsMultiOn p G') (e : (markedCocone m).postcomp G ≅ (markedCocone m).postcomp G') :
    ∃! θ : G ≅ G', ∀ D f x,
      θ.hom.app (((markedCocone m).cocone.leg D f).obj x) = (e.hom.hom.app D f).app x := by
  obtain ⟨θ, hθ, hu⟩ := existsUnique_markedHom m hV hG hG' e.hom.hom
  obtain ⟨θ', hθ', -⟩ := existsUnique_markedHom m hV hG' hG e.inv.hom
  have h₁ : θ ≫ θ' = 𝟙 G := by
    obtain ⟨_, -, h⟩ := existsUnique_markedHom m hV hG hG (e.hom ≫ e.inv).hom
    exact (h _ fun D f x => by rw [NatTrans.comp_app, hθ, hθ']; rfl).trans
      (h _ fun D f x => by rw [e.hom_inv_id]; rfl).symm
  have h₂ : θ' ≫ θ = 𝟙 G' := by
    obtain ⟨_, -, h⟩ := existsUnique_markedHom m hV hG' hG' (e.inv ≫ e.hom).hom
    exact (h _ fun D f x => by rw [NatTrans.comp_app, hθ, hθ']; rfl).trans
      (h _ fun D f x => by rw [e.inv_hom_id]; rfl).symm
  exact ⟨⟨θ, θ', h₁, h₂⟩, hθ, fun η hη => Iso.ext (hu η.hom hη)⟩

end FamPseudoOn

end FactorizationHomology.Bridge

end
