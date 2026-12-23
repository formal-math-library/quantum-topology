/-
Readings of morphisms of families of surfaces from their composites with the projections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Framed
import Canon.Bridge.Proofs.FactorizationHomology.Families.Singles
import Canon.PrTensor.OperadPairs

/-!
# Readings member by member

With an identification of the value at the projection of a family to a member with the projection,
a reading of a morphism of families is the same as readings of its composites with the projections.

* `hom_ext_inertHom`: a morphism of families is determined by its composites with the projections.
* `FamPseudo.InertIso`: identifications at the projections; `Frame.member`, `Reading.proj`.
* `FamPseudo.Reading.hom_ext`, `FamPseudo.Reading.exists_lift`: the universal property.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

/-- A morphism of families of surfaces is determined by its composites with the projections. -/
theorem hom_ext_inertHom {X Y : SurfFam.{w}} {F G : X ⟶ Y}
    (h : ∀ j, F ≫ inertHom Y j = G ≫ inertHom Y j) : F = G := by
  have key : ∀ (i : Fin X.1) (j : Fin Y.1),
      Fam.Hom.index F i = some j → Fam.Hom.index G i = some j := fun i j hi => by
    have e := congrFun (congrArg Fam.Hom.index (h j)) i
    rw [Fam.Hom.index_comp, Fam.Hom.index_comp, hi] at e
    cases hg : Fam.Hom.index G i with
    | none =>
      rw [hg] at e
      exact absurd ((index_inertHom_self Y j).symm.trans e) (Option.some_ne_none _)
    | some l =>
      rw [hg] at e
      by_contra hne
      have hl : Fam.Hom.index (inertHom Y j) l = none :=
        (congrFun (index_inertHom Y j) l).trans (if_neg fun hlj => hne (congrArg some hlj))
      exact absurd ((index_inertHom_self Y j).symm.trans (e.trans hl)) (Option.some_ne_none _)
  refine hom_ext_slots (funext fun i => ?_) fun i j hF hG => ?_
  · cases hi : Fam.Hom.index F i with
    | some j => exact (key i j hi).symm
    | none =>
      cases hg : Fam.Hom.index G i with
      | none => rfl
      | some j =>
        have e := congrFun (congrArg Fam.Hom.index (h j)) i
        rw [Fam.Hom.index_comp, Fam.Hom.index_comp, hi, hg] at e
        exact absurd ((index_inertHom_self Y j).symm.trans e.symm) (Option.some_ne_none _)
  · have e := index_inertHom_self Y j
    have hF' : Fam.Hom.index (F ≫ inertHom Y j) i = some 0 := by
      rw [Fam.Hom.index_comp, hF]
      exact e
    have hG' : Fam.Hom.index (G ≫ inertHom Y j) i = some 0 := by
      rw [Fam.Hom.index_comp, hG]
      exact e
    have hs := slot_congr (h j) hF' hG'
    rw [slot_comp F _ hF e hF', slot_comp G _ hG e hG', slot_inertHom Y j e] at hs
    exact (Category.comp_id _).symm.trans (hs.trans (Category.comp_id _))

variable {k : Type w} [CommRing k]

/-- Isomorphisms between the composites with all projections come from exactly one. -/
theorem existsUnique_cell_proj {X Y : PrOp.Fam.{w} k} (R R' : X ⟶ Y)
    (b : ∀ j, R ≫ Hom.proj Y j ⟶ R' ≫ Hom.proj Y j) :
    ∃! a : R ⟶ R', ∀ j, whiskerRight a (Hom.proj Y j) = b j := by
  have hidx : R.1.1 = R'.1.1 := funext fun o => by
    cases o with
    | none => exact R.2.1.trans R'.2.1.symm
    | some i =>
      have key : ∀ j, (Hom.index R i).bind (Hom.index (Hom.proj Y j)) =
          (Hom.index R' i).bind (Hom.index (Hom.proj Y j)) := fun j => by
        rw [← Hom.index_comp, ← Hom.index_comp]
        exact congrFun (b j).2 (some i)
      change Hom.index R i = Hom.index R' i
      cases hr : Hom.index R i with
      | none =>
        cases hr' : Hom.index R' i with
        | none => rfl
        | some j =>
          have := key j
          rw [hr, hr'] at this
          exact absurd ((Hom.index_proj_self Y j).symm.trans this.symm) (Option.some_ne_none _)
      | some j =>
        have := key j
        rw [hr] at this
        change Hom.index (Hom.proj Y j) j = _ at this
        rw [Hom.index_proj_self] at this
        cases hr' : Hom.index R' i with
        | none =>
          rw [hr'] at this
          cases this
        | some j' =>
          rw [hr'] at this
          change some 0 = Hom.index (Hom.proj Y j) j' at this
          rw [Hom.index_proj] at this
          by_cases hj : j' = j
          · rw [hj]
          · rw [if_neg hj] at this
            cases this
  refine ⟨Hom.homMk hidx (NatIso.ofComponents
      (fun x => Pi.isoMk fun j => (Hom.multiIso (b j)).app x)
      (fun u => funext fun j => (Hom.multiIso (b j)).hom.naturality u)), fun j => ?_,
    fun a ha => cell_ext fun x => funext fun j => ?_⟩
  · refine cell_ext fun x => funext fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrFun (cellApp_whiskerRight _ _ x) 0
  · exact (congrFun (cellApp_whiskerRight a (Hom.proj Y j) x) 0).symm.trans
      (congrFun (congrArg (fun t => cellApp t x) (ha j)) 0)

/-- An isomorphism and its inverse cancel before casts that cancel. -/
theorem cancel_comp_eqToHom {A : Type*} [Category A] {p p' q b b' : A} {c : p ⟶ q} {ci : q ⟶ p}
    (h : c ≫ ci = 𝟙 p) (e : p ⟶ p') (u : p' ⟶ b) (h₁ : b = b') (h₂ : b' = b) :
    (c ≫ ci ≫ e ≫ u ≫ eqToHom h₁) ≫ eqToHom h₂ = e ≫ u := by
  subst h₁
  simp [reassoc_of% h]

namespace FamPseudo

variable {P : Surface.{w + 1} false → Prop}
  (V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P)

/-- Identifications of the values at the projections of families to members with projections. -/
abbrev InertIso : Type (w + 2) :=
  ∀ (X : FamIn (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P)
    (i : Fin X.1.1),
    (V.val X ⟨surfSingle (X.1.2 i), fun _ => X.2 i⟩).obj ⟨inertHom X.1 i⟩ ⟶
      Hom.proj (V.obj X) i

variable {V}

/-- The frame of one member. -/
abbrev Frame.member (G : V.Frame) (j : Fin G.card) : V.Frame :=
  ⟨1, fun _ => G.obj j, fun _ => G.mem j, fun _ => G.cat j, fun _ => G.value_eq j⟩

/-- The projection of the family of a frame to a member. -/
abbrev Frame.inert (G : V.Frame) (j : Fin G.card) : G.fam.1 ⟶ (G.member j).fam.1 :=
  inertHom G.fam.1 j

namespace Reading

variable (ι : V.InertIso)

/-- The identification at a projection, in the categories of a frame. -/
def projIso : ∀ (G : V.Frame) (j : Fin G.card),
    (Frame.val G (G.member j)).obj ⟨G.inert j⟩ ⟶ Hom.proj G.cats j
  | ⟨n, a, ha, c, hc⟩, j => by
    obtain rfl := funext hc
    exact ι ⟨⟨n, a⟩, ha⟩ j

/-- The projection to a member, read as the projection. -/
def proj (G : V.Frame) (j : Fin G.card) : G ⟶ G.member j :=
  ⟨G.inert j, Hom.proj G.cats j, projIso ι G j⟩

variable {ι} {F G : V.Frame}

/-- Readings are equal as soon as their composites with the projections are. -/
theorem hom_ext {r r' : F ⟶ G} (h : ∀ j, r ≫ proj ι G j = r' ≫ proj ι G j) : r = r' := by
  obtain ⟨f, R, η⟩ := r
  obtain ⟨f', R', η'⟩ := r'
  obtain rfl : f = f' := hom_ext_inertHom fun j => congrArg Reading.hom (h j)
  obtain rfl : R = R' := Hom.ext_proj fun j => congrArg Reading.read (h j)
  have key : Groupoid.inv η ≫ η' = 𝟙 R :=
    (existsUnique_cell_proj R R fun j => 𝟙 _).unique (fun j => by
      have e : hcomp η (projIso ι G j) = hcomp η' (projIso ι G j) :=
        (cancel_epi (Frame.comp f (G.inert j))).1
          (eq_of_heq (Reading.mk.inj (h j)).2.2)
      have e' : ∀ (a : (Frame.val F G).obj ⟨f⟩ ⟶ R),
          hcomp a (projIso ι G j) = hcomp (𝟙 _) (projIso ι G j) ≫
            whiskerRight a (Hom.proj G.cats j) := fun a => by
        rw [whiskerRight, ← hcomp_comp, Category.id_comp, Category.comp_id]
      rw [e', e', cancel_epi] at e
      have : whiskerRight (Groupoid.inv η) (Hom.proj G.cats j) ≫
          whiskerRight η (Hom.proj G.cats j) =
          whiskerRight (Groupoid.inv η ≫ η') (Hom.proj G.cats j) := by
        rw [e, whiskerRight, whiskerRight, whiskerRight, ← hcomp_comp, Category.comp_id]
      rw [← this, whiskerRight, whiskerRight, ← hcomp_comp, Groupoid.inv_comp, Category.comp_id,
        hcomp_id])
      fun j => hcomp_id _ _
  obtain rfl : η' = η := by
    rw [← Category.id_comp η', ← Groupoid.comp_inv η, Category.assoc, key, Category.comp_id]
  rfl

/-- Readings of the composites with the projections give a reading. -/
theorem exists_lift (f : F.fam.1 ⟶ G.fam.1) (R : F.cats ⟶ G.cats)
    (r : ∀ j, F ⟶ G.member j) (hf : ∀ j, f ≫ G.inert j = (r j).hom)
    (hR : ∀ j, R ≫ Hom.proj G.cats j = (r j).read) :
    ∃ a : (Frame.val F G).obj ⟨f⟩ ⟶ R,
      ∀ j, (⟨f, R, a⟩ : F ⟶ G) ≫ proj ι G j = r j := by
  obtain ⟨a, ha, -⟩ := existsUnique_cell_proj ((Frame.val F G).obj ⟨f⟩) R fun j =>
    hcomp (𝟙 _) (Groupoid.inv (projIso ι G j)) ≫ Groupoid.inv (Frame.comp f (G.inert j)) ≫
      eqToHom (congrArg (fun t => (Frame.val F (G.member j)).obj ⟨t⟩) (hf j)) ≫ (r j).iso ≫
        eqToHom (hR j).symm
  refine ⟨a, fun j => ext' (hf j) (hR j) ?_⟩
  change (Frame.comp f (G.inert j) ≫ hcomp a (projIso ι G j)) ≫ _ = _
  have e' : hcomp a (projIso ι G j) =
      hcomp (𝟙 _) (projIso ι G j) ≫ whiskerRight a (Hom.proj G.cats j) := by
    rw [whiskerRight, ← hcomp_comp, Category.id_comp, Category.comp_id]
  rw [e', ha j, ← Category.assoc (hcomp (𝟙 _) (projIso ι G j)), ← hcomp_comp, Category.id_comp,
    Groupoid.comp_inv, hcomp_id]
  rw [Category.id_comp]
  exact cancel_comp_eqToHom (Groupoid.comp_inv _) _ _ _ _

/-- The reading with given composites with the projections. -/
def lift (f : F.fam.1 ⟶ G.fam.1) (R : F.cats ⟶ G.cats) (r : ∀ j, F ⟶ G.member j)
    (hf : ∀ j, f ≫ G.inert j = (r j).hom) (hR : ∀ j, R ≫ Hom.proj G.cats j = (r j).read) :
    F ⟶ G :=
  ⟨f, R, (exists_lift (ι := ι) f R r hf hR).choose⟩

theorem lift_proj (f : F.fam.1 ⟶ G.fam.1) (R : F.cats ⟶ G.cats) (r : ∀ j, F ⟶ G.member j)
    (hf : ∀ j, f ≫ G.inert j = (r j).hom) (hR : ∀ j, R ≫ Hom.proj G.cats j = (r j).read)
    (j : Fin G.card) : lift (ι := ι) f R r hf hR ≫ proj ι G j = r j :=
  (exists_lift (ι := ι) f R r hf hR).choose_spec j

end Reading

end FamPseudo

end FactorizationHomology.Bridge

end
