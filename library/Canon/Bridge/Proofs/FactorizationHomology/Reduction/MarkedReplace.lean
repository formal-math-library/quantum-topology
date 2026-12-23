/-
Families of marked surfaces with some members replaced by small neighbourhoods of their marks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedGerms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTuples

/-!
# Germs at some members

* `FactorizationHomology.Bridge.MemberGerms p`: at every member of a family a marked surface over
  it that hits the marks, the member itself where `p` holds and a union of marked discs elsewhere.
* `MemberGerms.exists_subset`: these can be chosen inside given open subsets around the marks.
* `MemberGerms.exists_lift`: a morphism whose images lie in them factors through them.
* `FactorizationHomology.Bridge.KeepsMembers`: morphisms that keep some members.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

/-- At every member a marked surface over it, the member itself where the property holds and a
union of marked discs elsewhere. -/
structure MemberGerms (X : coveringClass.{u}.Wide) (p : Fin X.fam.1 → Prop) where
  /-- The marked surface over a member. -/
  member : Fin X.fam.1 → MarkedPointSurface.{u}
  /-- Its map to the member. -/
  incl : ∀ j, member j ⟶ X.fam.2 j
  mem_range : ∀ j, ∀ q ∈ (X.fam.2 j).marks, q ∈ range (MarkedPointSurface.forget.map (incl j))
  eq_of : ∀ j, p j → ∃ e : member j = X.fam.2 j, incl j = eqToHom e
  isDiskUnion_of_not : ∀ j, ¬ p j → (member j).IsDiskUnion

namespace MemberGerms

variable {X : coveringClass.{u}.Wide} {p : Fin X.fam.1 → Prop}

/-- There are germs inside any open subsets around the marks. -/
theorem exists_subset (p : Fin X.fam.1 → Prop) (O : ∀ j, Opens (X.fam.2 j).surface)
    (hO : ∀ j, ∀ q ∈ (X.fam.2 j).marks, q ∈ O j) :
    ∃ W : MemberGerms X p, ∀ j, ¬ p j →
      range (MarkedPointSurface.forget.map (W.incl j)) ⊆ (O j : Set (X.fam.2 j).surface) := by
  have h : ∀ j, ∃ (K : MarkedPointSurface.{u}) (ι : K ⟶ X.fam.2 j),
      (∀ q ∈ (X.fam.2 j).marks, q ∈ range (MarkedPointSurface.forget.map ι)) ∧
        (p j → ∃ e : K = X.fam.2 j, ι = eqToHom e) ∧
          (¬ p j → K.IsDiskUnion ∧ range (MarkedPointSurface.forget.map ι) ⊆
            (O j : Set (X.fam.2 j).surface)) := fun j => by
    by_cases hp : p j
    · exact ⟨_, 𝟙 _, fun q _ => ⟨q, MarkedPointSurface.forget.map_id_apply _ _⟩,
        fun _ => ⟨rfl, rfl⟩, fun h => absurd hp h⟩
    · obtain ⟨U, hUO, hU, hd⟩ := exists_markedGerm ⟨X.fam.2 j⟩ (O j) (hO j)
      exact ⟨_, restrictMarkedHom ⟨X.fam.2 j⟩ U, fun q hq => ⟨⟨q, hU q hq⟩, rfl⟩,
        fun h => absurd h hp, fun _ => ⟨hd, (range_restrictMarkedHom ⟨X.fam.2 j⟩ U).subset.trans
          hUO⟩⟩
  choose K ι hι he hd using h
  exact ⟨⟨K, ι, hι, he, fun j hj => (hd j hj).1⟩, fun j hj => (hd j hj).2⟩

theorem nonempty (p : Fin X.fam.1 → Prop) : Nonempty (MemberGerms X p) :=
  let ⟨W, _⟩ := exists_subset p (fun _ => ⊤) fun _ _ _ => trivial
  ⟨W⟩

variable (W : MemberGerms X p)

theorem range_incl_of {j : Fin X.fam.1} (hj : p j) :
    range (MarkedPointSurface.forget.map (W.incl j)) = univ := by
  obtain ⟨e, he⟩ := W.eq_of j hj
  rw [he]
  exact range_eqToHom e
where
  range_eqToHom {A B : MarkedPointSurface.{u}} (e : A = B) :
      range (MarkedPointSurface.forget.map (eqToHom e)) = univ := by
    subst e
    exact eq_univ_of_forall fun x => ⟨x, MarkedPointSurface.forget.map_id_apply _ _⟩

/-- The family of the germs. -/
abbrev fam : coveringClass.{u}.Wide :=
  ⟨⟨X.fam.1, W.member⟩⟩

theorem exists_hom : ∃ g : W.fam ⟶ X, Fam.Hom.index g.1 = some ∧
    ∀ j (h : Fam.Hom.index g.1 j = some j), slot g.1 h = W.incl j := by
  obtain ⟨F, hF, hs⟩ := exists_hom_of_slots (X := W.fam.fam) (Y := X.fam) some
    (fun i j h => W.incl i ≫ eqToHom (congrArg X.fam.2 (Option.some_injective _ h)))
    (fun i j h => injective_markedForget_map _) (fun i i' hne j h h' =>
      absurd ((Option.some_injective _ h).trans (Option.some_injective _ h').symm) hne)
  have hs' : ∀ j (h : Fam.Hom.index F j = some j), slot F h = W.incl j := fun j h =>
    (hs j j rfl h).trans (Category.comp_id _)
  refine ⟨⟨F, fun j q hq => ⟨j, _, slot_spec F (congrFun hF j), ?_⟩⟩, hF, hs'⟩
  rw [hs' j]
  exact W.mem_range j q hq

/-- The inclusion of the germs in the family. -/
def hom : W.fam ⟶ X :=
  W.exists_hom.choose

theorem index_hom : Fam.Hom.index W.hom.1 = some :=
  W.exists_hom.choose_spec.1

theorem slot_hom (j : Fin X.fam.1) (h : Fam.Hom.index W.hom.1 j = some j) :
    slot W.hom.1 h = W.incl j :=
  W.exists_hom.choose_spec.2 j h

theorem index_comp_hom {D : coveringClass.{u}.Wide} (a : D ⟶ W.fam) (i : Fin D.fam.1) :
    Fam.Hom.index (a ≫ W.hom).1 i = Fam.Hom.index a.1 i := by
  refine (Fam.Hom.index_comp a.1 W.hom.1 i).trans ?_
  rcases Fam.Hom.index a.1 i with _ | j
  · rfl
  · exact congrFun W.index_hom j

theorem mono_hom : Mono W.hom := by
  refine ⟨fun {Z} a b h => FamClass.wide_ext (hom_ext_slots (funext fun i =>
    (W.index_comp_hom a i).symm.trans ((congrArg (fun F => Fam.Hom.index F.1 i) h).trans
      (W.index_comp_hom b i))) fun i j ha hb => ?_)⟩
  have hj := congrFun W.index_hom j
  have h₁ : Fam.Hom.index (a.1 ≫ W.hom.1) i = some j := (W.index_comp_hom a i).trans ha
  have h₂ : Fam.Hom.index (b.1 ≫ W.hom.1) i = some j := (W.index_comp_hom b i).trans hb
  have key := ((slot_comp a.1 W.hom.1 ha hj h₁).symm.trans
    (slot_congr (congrArg Subtype.val h) h₁ h₂)).trans (slot_comp b.1 W.hom.1 hb hj h₂)
  rw [slot_hom] at key
  exact Subtype.ext (Subtype.ext (ContinuousMap.ext fun x => injective_markedForget_map (W.incl j)
    (congrArg (fun f : Z.fam.2 i ⟶ X.fam.2 j => MarkedPointSurface.forget.map f x) key)))

/-- A morphism whose images lie in the germs factors through them. -/
theorem exists_lift {D : coveringClass.{u}.Wide} (f : D ⟶ X)
    (hf : ∀ i j (h : Fam.Hom.index f.1 i = some j),
      range (MarkedPointSurface.forget.map (slot f.1 h)) ⊆
        range (MarkedPointSurface.forget.map (W.incl j))) :
    ∃ a : D ⟶ W.fam, a ≫ W.hom = f := by
  choose l hl using fun i j h => exists_markedFactor _ _ (hf i j h)
  have hval : ∀ i j h x, MarkedPointSurface.forget.map (W.incl j)
      (MarkedPointSurface.forget.map (l i j h) x) = MarkedPointSurface.forget.map (slot f.1 h) x :=
    fun i j h x =>
      congrArg (fun g : D.fam.2 i ⟶ X.fam.2 j => MarkedPointSurface.forget.map g x) (hl i j h)
  obtain ⟨A, hA, hs⟩ := exists_hom_of_slots (X := D.fam) (Y := W.fam.fam)
    (Fam.Hom.index (X := D.fam) (Y := X.fam) f.1) l
    (fun i j h => injective_markedForget_map _) (fun i i' hne j h h' => disjoint_left.2 <| by
      rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
      exact disjoint_left.1 (disjoint_slot f.1 hne h h') ⟨x, rfl⟩
        ⟨x', ((hval i' j h' x').symm.trans (congrArg _ hx')).trans (hval i j h x)⟩)
  have hcov : MarkedPointSurface.CoversMarks A := fun j q hq => by
    obtain ⟨i, g, hg, x, hx⟩ := f.2 j _ (((W.incl j).2 q).2 hq)
    have hi := Fam.Hom.index_of_eq_inr f.1 hg
    obtain rfl := slot_eq f.1 hi hg
    refine ⟨i, _, slot_spec A ((congrFun hA i).trans hi), x, ?_⟩
    rw [hs i j hi]
    exact injective_markedForget_map (W.incl j) ((hval i j hi x).trans hx)
  refine ⟨⟨A, hcov⟩, FamClass.wide_ext (hom_ext_slots (funext fun i =>
    (W.index_comp_hom (D := D) ⟨A, hcov⟩ i).trans (congrFun hA i)) fun i j hF hG => ?_)⟩
  have hAi : Fam.Hom.index A i = some j := (congrFun hA i).trans hG
  refine (slot_comp A W.hom.1 hAi (congrFun W.index_hom j) hF).trans ?_
  rw [hs i j hG, slot_hom]
  exact hl i j hG

end MemberGerms

/-- A morphism of families keeps the members with a property: each has exactly one source, which
is the member itself. -/
def KeepsMembers {D' D : coveringClass.{u}.Wide} (q : Fin D.fam.1 → Prop) (a : D' ⟶ D) : Prop :=
  ∀ i, q i → ∃ (i' : Fin D'.fam.1) (h : Fam.Hom.index a.1 i' = some i),
    (∀ l, Fam.Hom.index a.1 l = some i → l = i') ∧
      ∃ e : D'.fam.2 i' = D.fam.2 i, slot a.1 h = eqToHom e

theorem MemberGerms.keepsMembers_hom {X : coveringClass.{u}.Wide} {p : Fin X.fam.1 → Prop}
    (W : MemberGerms X p) : KeepsMembers p W.hom := fun j hj => by
  obtain ⟨e, he⟩ := W.eq_of j hj
  exact ⟨j, congrFun W.index_hom j, fun l hl =>
    Option.some_injective _ ((congrFun W.index_hom l).symm.trans hl),
    e, (W.slot_hom j _).trans he⟩

/-- Keeping is closed under composition. -/
theorem KeepsMembers.comp {Z D' D : coveringClass.{u}.Wide} {q : Fin D.fam.1 → Prop}
    {q' : Fin D'.fam.1 → Prop} {b : Z ⟶ D'} {a : D' ⟶ D} (hb : KeepsMembers q' b)
    (ha : KeepsMembers q a) (hq : ∀ i' i, Fam.Hom.index a.1 i' = some i → q i → q' i') :
    KeepsMembers q (b ≫ a) := fun i hi => by
  obtain ⟨i', h, hu, e, he⟩ := ha i hi
  obtain ⟨z, hz, hzu, e', he'⟩ := hb i' (hq i' i h hi)
  have hc : Fam.Hom.index (b ≫ a).1 z = some i := (Fam.Hom.index_comp b.1 a.1 z).trans
    ((congrArg (fun o => Option.bind o (Fam.Hom.index a.1)) hz).trans h)
  refine ⟨z, hc, fun l hl => ?_, e'.trans e, ?_⟩
  · obtain ⟨j, hj, hji⟩ := Option.bind_eq_some_iff.1 ((Fam.Hom.index_comp b.1 a.1 l).symm.trans hl)
    obtain rfl := hu j hji
    exact hzu l hj
  · refine (slot_comp b.1 a.1 hz h hc).trans ?_
    rw [he, he', eqToHom_trans]

end FactorizationHomology.Bridge

end
