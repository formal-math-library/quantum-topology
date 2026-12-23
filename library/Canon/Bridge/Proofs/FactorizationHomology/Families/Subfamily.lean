/-
The family of some of the members of a family.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Restrict
import Canon.Bridge.Proofs.FactorizationHomology.Families.Selections

/-!
# Some of the members of a family

* `subFam X ι`, `subIn`, `subOut`: the family of the members with the indices `ι l`, its
  inclusion and the projection to it.
* `bijective_whiskerLeft_of_full`: composition with a full functor that is surjective on objects
  is bijective on transformations.
* `FamPseudo.cocone_ext_restrict`: maps of cocones that only see some members are determined by
  their values where the other members are dropped.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open OperadicNerve Surface

section Sub

variable (X : SurfFam.{w}) {n : ℕ} (ι : Fin n → Fin X.1)

/-- The family of the members with the given indices. -/
abbrev subFam : SurfFam.{w} :=
  ⟨n, fun l => X.2 (ι l)⟩

variable {X ι} (hι : Function.Injective ι)

/-- The inclusion of the family of some members. -/
def subIn : subFam X ι ⟶ X :=
  selectHom (fun l => some (ι l)) (fun _ _ h => congrArg X.2 (Option.some_injective _ h))
    fun _ _ _ h h' => hι ((Option.some_injective _ h).trans (Option.some_injective _ h').symm)

theorem exists_subIndex (ι : Fin n → Fin X.1) (hι : Function.Injective ι) :
    ∃ α : Fin X.1 → Option (Fin n), ∀ i l, α i = some l ↔ ι l = i := by
  classical
  refine ⟨fun i => if h : ∃ l, ι l = i then some h.choose else none, fun i l => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · by_cases h' : ∃ l, ι l = i
    · exact (Option.some_injective _ ((dif_pos h').symm.trans h)) ▸ h'.choose_spec
    · exact absurd ((dif_neg h').symm.trans h).symm (Option.some_ne_none l)
  · have h' : ∃ l, ι l = i := ⟨l, h⟩
    exact (dif_pos h').trans (congrArg some (hι (h'.choose_spec.trans h.symm)))

/-- The index map of the projection to the family of some members. -/
def subIndex : Fin X.1 → Option (Fin n) :=
  (exists_subIndex ι hι).choose

theorem subIndex_eq_some {i : Fin X.1} {l : Fin n} : subIndex hι i = some l ↔ ι l = i :=
  (exists_subIndex ι hι).choose_spec i l

/-- The projection to the family of some members. -/
def subOut : X ⟶ subFam X ι :=
  selectHom (subIndex hι) (fun _ _ h => congrArg X.2 ((subIndex_eq_some hι).1 h).symm)
    fun _ _ _ h h' => ((subIndex_eq_some hι).1 h).symm.trans ((subIndex_eq_some hι).1 h')

theorem index_subIn (l : Fin n) : Fam.Hom.index (subIn hι) l = some (ι l) :=
  congrFun (index_selectHom (X := subFam X ι) (Y := X) (fun l => some (ι l)) _ _) l

theorem index_subOut (i : Fin X.1) : Fam.Hom.index (subOut hι) i = subIndex hι i :=
  congrFun (index_selectHom _ _ _) i

/-- The inclusion followed by a projection to a member is the projection. -/
theorem subIn_comp_inertHom (l : Fin n) :
    subIn hι ≫ inertHom X (ι l) = inertHom (subFam X ι) l := by
  refine hom_ext_slots (funext fun (i : Fin n) => ?_) fun i j hF hG => ?_
  · rw [Fam.Hom.index_comp, index_subIn, Option.bind_some, index_inertHom, index_inertHom]
    exact if_congr hι.eq_iff rfl rfl
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hil : i = l := by
      by_contra hne
      rw [index_inertHom] at hG
      exact Option.some_ne_none _ (hG.symm.trans (if_neg hne))
    subst hil
    rw [slot_comp _ _ (index_subIn hι i) (index_inertHom_self X (ι i)) hF, slot_inertHom,
      slot_inertHom]
    exact (congrArg (· ≫ _) ((slot_selectHom _ _ _ (index_subIn hι i)).trans
      (eqToHom_refl _ _))).trans (Category.comp_id _)

/-- The projection followed by the inclusion drops the other members. -/
theorem subOut_comp_subIn :
    subOut hι ≫ subIn hι = restrictHom X fun i => i ∈ Set.range ι := by
  have hidx : ∀ i, Fam.Hom.index (subOut hι ≫ subIn hι) i =
      Fam.Hom.index (restrictHom X fun i => i ∈ Set.range ι) i := fun i => by
    rw [Fam.Hom.index_comp, index_subOut]
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨l, rfl⟩ := hi
      rw [(subIndex_eq_some hι).2 rfl, index_restrictHom ⟨l, rfl⟩]
      exact index_subIn hι l
    · rw [index_restrictHom_of_not hi]
      cases h : subIndex hι i with
      | none => rfl
      | some l => exact absurd ⟨l, (subIndex_eq_some hι).1 h⟩ hi
  refine hom_ext_slots (funext hidx) fun i j hF hG => ?_
  have hi : i ∈ Set.range ι := by_contra fun hi =>
    Option.some_ne_none j (hG.symm.trans (index_restrictHom_of_not hi))
  obtain ⟨l, rfl⟩ := hi
  obtain rfl : ι l = j :=
    Option.some_injective _ ((index_restrictHom ⟨l, rfl⟩).symm.trans hG)
  have hl : Fam.Hom.index (subOut hι) (ι l) = some l :=
    (index_subOut hι _).trans ((subIndex_eq_some hι).2 rfl)
  rw [slot_comp _ _ hl (index_subIn hι l) hF, slot_restrictHom]
  exact (congrArg₂ (· ≫ ·) ((slot_selectHom _ _ _ hl).trans (eqToHom_refl _ _))
    ((slot_selectHom _ _ _ (index_subIn hι l)).trans (eqToHom_refl _ _))).trans
      (Category.comp_id _)

end Sub

/-- Composition with a full functor that is surjective on objects is bijective on
transformations. -/
theorem bijective_whiskerLeft_of_full {A B C : Type*} [Category A] [Category B] [Category C]
    (P : A ⥤ B) [P.Full] (hP : Function.Surjective P.obj) (G G' : B ⥤ C) :
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft P η := by
  refine ⟨fun η η' h => NatTrans.ext (funext fun y => ?_), fun η => ?_⟩
  · obtain ⟨x, rfl⟩ := hP y
    exact NatTrans.congr_app h x
  · choose σ hσ using hP
    refine ⟨{ app := fun y => eqToHom (congrArg G.obj (hσ y).symm) ≫ η.app (σ y) ≫
                eqToHom (congrArg G'.obj (hσ y))
              naturality := fun y y' u => ?_ }, NatTrans.ext (funext fun x => ?_)⟩
    · obtain ⟨v, hv⟩ := P.map_surjective (eqToHom (hσ y) ≫ u ≫ eqToHom (hσ y').symm)
      exact natural_paste (congrArg G.obj (hσ y)) (congrArg G.obj (hσ y'))
        (congrArg G'.obj (hσ y)) (congrArg G'.obj (hσ y')) (η.naturality v)
        ((congrArg G.map hv).trans (by simp [eqToHom_map]))
        ((congrArg G'.map hv).trans (by simp [eqToHom_map]))
    · obtain ⟨v, hv⟩ := P.map_surjective (eqToHom (hσ (P.obj x)))
      exact unit_paste (congrArg G.obj (hσ (P.obj x))) (congrArg G'.obj (hσ (P.obj x)))
        (η.naturality v) ((congrArg G.map hv).trans (eqToHom_map _ _))
        ((congrArg G'.map hv).trans (eqToHom_map _ _))
where
  natural_paste {a a' b b' s s' t t' : C} {g : a ⟶ a'} {g' : b ⟶ b'} {Gv : s ⟶ s'}
      {Gv' : t ⟶ t'} {η : s ⟶ t} {η' : s' ⟶ t'} (ea : s = a) (ea' : s' = a') (eb : t = b)
      (eb' : t' = b') (h : Gv ≫ η' = η ≫ Gv')
      (hG : Gv = eqToHom ea ≫ g ≫ eqToHom ea'.symm)
      (hG' : Gv' = eqToHom eb ≫ g' ≫ eqToHom eb'.symm) :
      g ≫ eqToHom ea'.symm ≫ η' ≫ eqToHom eb' =
        (eqToHom ea.symm ≫ η ≫ eqToHom eb) ≫ g' := by
    subst ea ea' eb eb' hG hG'
    simpa using h
  unit_paste {a b s t : C} {Gv : s ⟶ a} {Gv' : t ⟶ b} {η : s ⟶ t} {η' : a ⟶ b} (ea : s = a)
      (eb : t = b) (h : Gv ≫ η' = η ≫ Gv') (hG : Gv = eqToHom ea) (hG' : Gv' = eqToHom eb) :
      eqToHom ea.symm ≫ η ≫ eqToHom eb = η' := by
    subst ea eb hG hG'
    simpa using h.symm

section Comap

variable {I J : Type} {A : I → Type*} [∀ i, Category (A i)] {ι : J → I}

theorem surjective_comap (hι : Function.Injective ι) (hA : ∀ i, Nonempty (A i)) :
    Function.Surjective (Pi.comap A ι).obj := by
  classical
  intro y
  have : ∀ i, ∃ x : A i, ∀ j (h : ι j = i), x = h ▸ y j := fun i => by
    by_cases h : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := h
      exact ⟨y j, fun j' h => by obtain rfl := hι h; rfl⟩
    · exact ⟨(hA i).some, fun j hj => absurd ⟨j, hj⟩ h⟩
  choose x hx using this
  exact ⟨x, funext fun j => hx (ι j) j rfl⟩

theorem full_comap (hι : Function.Injective ι) [∀ i, HasZeroMorphisms (A i)] :
    (Pi.comap A ι).Full := ⟨fun {x y} u => by
  classical
  have : ∀ i, ∃ v : x i ⟶ y i, ∀ j (h : ι j = i), v = h ▸ u j := fun i => by
    by_cases h : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := h
      exact ⟨u j, fun j' h => by obtain rfl := hι h; rfl⟩
    · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h⟩
  choose v hv using this
  exact ⟨v, funext fun j => hv (ι j) j rfl⟩⟩

end Comap

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} (hV : V.HasProjections)
  {X : SurfFam.{w}} {P : Fin X.1 → Prop} {E : Pr.{w, w, w + 1} k}

include hV in
/-- Maps of cocones that only see the members with a property are determined by their values
where the other members are dropped. -/
theorem cocone_ext_restrict {H H' : V.diskFunctor.PathCocone X E.carrier}
    (hH : ∀ (D : DiskFam.{w}) (f : D.1 ⟶ X), IsMultiOn (pullProp f P) (H.cocone.leg D f))
    {a b : H ⟶ H'}
    (h : ∀ (D : DiskFam.{w}) (f : D.1 ⟶ X),
      a.hom.app D (f ≫ restrictHom X P) = b.hom.app D (f ≫ restrictHom X P)) : a = b := by
  refine DiskFunctor.PathCocone.hom_ext fun D f => NatTrans.ext (funext fun x => ?_)
  let e := restrictHom D.1 (pullProp f P)
  let ex := ((V.diskFunctor.map D D).obj ⟨e⟩).obj x
  let κ := (restrictCell hV D (pullProp f P)).app x
  have ha := NatTrans.congr_app (a.hom.comm e f _ (restrictHom_comp f P)) x
  have hb := NatTrans.congr_app (b.hom.comm e f _ (restrictHom_comp f P)) x
  have he : (a.hom.app D f).app ex = (b.hom.app D f).app ex :=
    (cancel_epi ((H.cocone.cell e f _ (restrictHom_comp f P)).hom.app x)).1
      (ha.symm.trans ((congrArg (fun t => t.app x ≫ _) (h D f)).trans hb))
  have : IsIso ((H.cocone.leg D f).map κ) :=
    (hH D f).isIso_map _ fun _ hi => isIso_restrictCell_app hV D _ x hi
  refine (cancel_epi ((H.cocone.leg D f).map κ)).1 ?_
  exact ((a.hom.app D f).naturality κ).trans
    ((congrArg (· ≫ _) he).trans ((b.hom.app D f).naturality κ).symm)

end FamPseudo

end FactorizationHomology.Bridge

end
