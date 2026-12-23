/-
Representatives of the families of unions of planes over a family of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Cover
import Canon.Bridge.Proofs.FactorizationHomology.Families.Singles
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Representatives
import Canon.Lemmas.FactorizationHomology.SurfaceUnion

/-!
# Representatives over a family

* `exists_union`: unions of planes with disjoint images lie, as a cover, in a union of planes.
* `memberwise`: morphisms of families member by member.
* `familyRepresentatives R`: from representatives at the members, representatives of the families
  of unions of planes over a family.
-/

open CategoryTheory Set TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open OperadicNerve Surface

/-- Unions of planes with disjoint images cover a union of planes over the target. -/
theorem exists_union {M : Surface.{w + 1} false} {ι : Type} [Fintype ι]
    {D : ι → Surface.{w + 1} false} (hD : ∀ i, (D i).IsDiskUnion false) (g : ∀ i, D i ⟶ M)
    (hg : Pairwise fun i j =>
      Disjoint (range (Hom.toContinuousMap (g i))) (range (Hom.toContinuousMap (g j)))) :
    ∃ (K : Surface.{w + 1} false) (e : K ⟶ M) (c : ∀ i, D i ⟶ K),
      K.IsDiskUnion false ∧ IsCover c ∧ ∀ i, c i ≫ e = g i := by
  classical
  let U : Opens M := ⨆ i, imageOpens (g i)
  have hU : range (Hom.toContinuousMap (M.ofRestrict U)) =
      ⋃ i, range (Hom.toContinuousMap (g i)) :=
    (range_ofRestrict U).trans (Opens.coe_iSup _)
  choose c hc using fun i => Surface.exists_comp_eq_of_range_subset (M.ofRestrict U) (g i)
    (hU ▸ subset_iUnion (fun i => range (Hom.toContinuousMap (g i))) i)
  have happ : ∀ i x, Hom.toContinuousMap (M.ofRestrict U) (Hom.toContinuousMap (c i) x) =
      Hom.toContinuousMap (g i) x := fun i x =>
    congrArg (fun f => Hom.toContinuousMap f x) (hc i)
  have hdisj : ∀ i j, i ≠ j →
      Disjoint (range (Hom.toContinuousMap (c i))) (range (Hom.toContinuousMap (c j))) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro y ⟨x, rfl⟩ ⟨x', hx'⟩
    exact disjoint_left.1 (hg hij) ⟨x, (happ i x).symm⟩ ⟨x', (happ j x').symm.trans
      (congrArg (Hom.toContinuousMap (M.ofRestrict U)) hx')⟩
  have hcov : ∀ y : M.restrict U, ∃ i x, Hom.toContinuousMap (c i) x = y := fun y => by
    obtain ⟨i, x, hx⟩ := mem_iUnion.1 (hU ▸ mem_range_self
      (f := Hom.toContinuousMap (M.ofRestrict U)) y)
    exact ⟨i, x, Hom.injective (M.ofRestrict U) ((happ i x).trans hx)⟩
  choose k σ φ hσ _ hφd hφc using hD
  refine ⟨M.restrict U, M.ofRestrict U, c, ?_, ⟨fun i j h => hdisj i j h, hcov⟩, hc⟩
  refine IsDiskUnion.of_fintype (ι := Σ i, Fin (k i)) (fun a => σ a.1 a.2)
    (fun a => φ a.1 a.2 ≫ c a.1) (fun a => hσ a.1 a.2) (fun _ => trivial) ?_ ?_
  · rintro ⟨i, a⟩ ⟨j, b⟩ hne
    change Disjoint (range (Hom.toContinuousMap (φ i a ≫ c i)))
      (range (Hom.toContinuousMap (φ j b ≫ c j)))
    rw [Hom.toContinuousMap_comp, Hom.toContinuousMap_comp, ContinuousMap.coe_comp,
      ContinuousMap.coe_comp, range_comp, range_comp]
    by_cases hij : i = j
    · subst hij
      exact disjoint_image_of_injective (Hom.injective (c i))
        (hφd i fun h => hne (congrArg (Sigma.mk i) h))
    · exact (hdisj i j hij).mono (image_subset_range _ _) (image_subset_range _ _)
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, x, rfl⟩ := hcov y
    obtain ⟨a, z, hz⟩ := mem_iUnion.1 ((hφc i).symm ▸ mem_univ x)
    refine mem_iUnion.2 ⟨⟨i, a⟩, z, ?_⟩
    exact (congrArg (fun f : C(_, _) => f z) (Hom.toContinuousMap_comp (φ i a) (c i))).trans
      (congrArg (fun y => Hom.toContinuousMap (c i) y) hz)

variable {X Y Z : SurfFam.{w}}

/-- The members of a given family, as a family with the same indices. -/
abbrev withMembers (X : SurfFam.{w}) (A : Fin X.1 → Surface.{w + 1} false) : SurfFam.{w} :=
  ⟨X.1, A⟩

section Memberwise

variable {A B C : Fin X.1 → Surface.{w + 1} false}

theorem exists_memberwiseHom (f : ∀ i, A i ⟶ B i) :
    ∃ F : withMembers X A ⟶ withMembers X B, Fam.Hom.index F = some ∧
      ∀ (i : Fin X.1) (hF : Fam.Hom.index F i = some i), slot F hF = f i := by
  obtain ⟨F, hF, hslot⟩ := exists_hom_of_slots (X := withMembers X A) (Y := withMembers X B) some
    (fun i j h => f i ≫ eqToHom (congrArg B (Option.some_injective _ h)))
    (fun i j h => Surface.Hom.injective (f i ≫ eqToHom _)) (fun i i' hne j h h' =>
      absurd ((Option.some_injective _ h).trans (Option.some_injective _ h').symm) hne)
  exact ⟨F, hF, fun i hi => (hslot i i rfl hi).trans (Category.comp_id _)⟩

/-- The morphism of families given member by member. -/
def memberwise (f : ∀ i, A i ⟶ B i) : withMembers X A ⟶ withMembers X B :=
  (exists_memberwiseHom f).choose

theorem index_memberwise (f : ∀ i, A i ⟶ B i) : Fam.Hom.index (memberwise f) = some :=
  (exists_memberwiseHom f).choose_spec.1

theorem slot_memberwise (f : ∀ i, A i ⟶ B i) (i : Fin X.1)
    (h : Fam.Hom.index (memberwise f) i = some i) : slot (memberwise f) h = f i :=
  (exists_memberwiseHom f).choose_spec.2 i h

theorem memberwise_comp (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i) :
    memberwise f ≫ memberwise g = memberwise fun i => f i ≫ g i := by
  have hidx : Fam.Hom.index (memberwise f ≫ memberwise g) = some := funext fun i =>
    (Fam.Hom.index_comp _ _ i).trans (by
      rw [index_memberwise]
      exact congrFun (index_memberwise g) i)
  refine hom_ext_slots (hidx.trans (index_memberwise fun i => f i ≫ g i).symm) fun i j hF hG => ?_
  obtain rfl : i = j := Option.some_injective _ ((congrFun hidx i).symm.trans hF)
  rw [slot_comp _ _ (congrFun (index_memberwise f) i) (congrFun (index_memberwise g) i),
    slot_memberwise, slot_memberwise, slot_memberwise]

theorem eq_memberwise (F : withMembers X A ⟶ withMembers X B) (hF : Fam.Hom.index F = some) :
    F = memberwise fun i => slot F (congrFun hF i) :=
  hom_ext_slots (hF.trans (index_memberwise fun i => slot F (congrFun hF i)).symm)
    fun i j h h' => by
    obtain rfl : i = j := Option.some_injective _ ((congrFun hF i).symm.trans h)
    rw [slot_memberwise]

/-- Member by member morphisms are monomorphisms. -/
theorem mono_memberwise (f : ∀ i, A i ⟶ B i) : Mono (memberwise f) := by
  refine ⟨fun {W} p q hpq => ?_⟩
  have hidx : ∀ (r : W ⟶ withMembers X A) (m : Fin W.1),
      Fam.Hom.index (r ≫ memberwise f) m = Fam.Hom.index r m := fun r m =>
    (Fam.Hom.index_comp _ _ m).trans (by rw [index_memberwise]; cases Fam.Hom.index r m <;> rfl)
  have hi : Fam.Hom.index p = Fam.Hom.index q := funext fun m =>
    (hidx p m).symm.trans ((congrFun (congrArg Fam.Hom.index hpq) m).trans (hidx q m))
  refine hom_ext_slots hi fun m l hp hq => ?_
  have := mono_hom (f l)
  rw [← cancel_mono (f l)]
  have h₁ := slot_comp p (memberwise f) hp (congrFun (index_memberwise f) l)
    ((hidx p m).trans hp)
  have h₂ := slot_comp q (memberwise f) hq (congrFun (index_memberwise f) l)
    ((hidx q m).trans hq)
  rw [slot_memberwise] at h₁ h₂
  exact h₁.symm.trans ((slot_congr hpq _ _).trans h₂)

end Memberwise

section Representatives

variable {J : Fin X.1 → Type*}
  (R : ∀ l, DiskFunctor.Representatives (Surface.IsDiskUnion false) (X.2 l) (J l))

/-- The family of chosen unions of planes over the members. -/
abbrev repsFam (j : ∀ l, J l) : DiskFam.{w} :=
  ⟨withMembers X fun l => ((R l).obj (j l)).1, fun l => ((R l).obj (j l)).2⟩

/-- Its morphism to the family. -/
abbrev repsIncl (j : ∀ l, J l) : (repsFam R j).1 ⟶ X :=
  memberwise fun l => (R l).incl (j l)

/-- The representative of an object over a member lies in every chosen union of planes through
which the object factors. -/
def IsMinimal : Prop :=
  ∀ (l : Fin X.1) (K : DiskSurf.{w}) (e : K.1 ⟶ X.2 l) (j : J l) (q : K.1 ⟶ ((R l).obj j).1),
    q ≫ (R l).incl j = e →
      ∃ p, p ≫ (R l).incl j = (R l).incl ((R l).rep K e)

variable (D : DiskFam.{w}) (f : D.1 ⟶ X)

/-- The members sent to an index. -/
abbrev Over (l : Fin X.1) : Type :=
  {i : Fin D.1.1 // Fam.Hom.index f i = some l}

theorem exists_member_union (l : Fin X.1) :
    ∃ (K : DiskSurf.{w}) (e : K.1 ⟶ X.2 l) (c : ∀ i : Over D f l, D.1.2 i.1 ⟶ K.1),
      IsCover c ∧ ∀ i, c i ≫ e = slot f i.2 := by
  obtain ⟨K, e, c, hK, hc, he⟩ := exists_union (ι := Over D f l) (fun i => D.2 i.1)
    (fun i => slot f i.2) fun i i' hne =>
      disjoint_slot f (fun h => hne (Subtype.ext h)) i.2 i'.2
  exact ⟨⟨K, hK⟩, e, c, hc, he⟩

/-- The index of the union of the images in a member. -/
def memberRep (l : Fin X.1) : J l :=
  (R l).rep (exists_member_union D f l).choose (exists_member_union D f l).choose_spec.choose

theorem exists_toMemberRep (hmin : IsMinimal R) (l : Fin X.1) :
    ∃ t : ∀ i : Over D f l, D.1.2 i.1 ⟶ ((R l).obj (memberRep R D f l)).1,
      (∀ i, t i ≫ (R l).incl (memberRep R D f l) = slot f i.2) ∧
        ∀ (j : J l) (a : ∀ i : Over D f l, D.1.2 i.1 ⟶ ((R l).obj j).1),
          (∀ i, a i ≫ (R l).incl j = slot f i.2) →
            ∃ p, (∀ i, t i ≫ p = a i) ∧ p ≫ (R l).incl j = (R l).incl (memberRep R D f l) := by
  let K := (exists_member_union D f l).choose
  let e := (exists_member_union D f l).choose_spec.choose
  obtain ⟨c, hc, hce⟩ := (exists_member_union D f l).choose_spec.choose_spec
  have ht : ∀ i, (c i ≫ (R l).toRep K e) ≫ (R l).incl (memberRep R D f l) = slot f i.2 := fun i =>
    (Category.assoc _ _ _).trans ((congrArg (c i ≫ ·) ((R l).toRep_incl K e)).trans (hce i))
  refine ⟨fun i => c i ≫ (R l).toRep K e, ht, fun j a ha => ?_⟩
  obtain ⟨q, hq⟩ := hc.exists_glue a fun i i' hne => by
    refine disjoint_left.2 ?_
    rintro y ⟨x, rfl⟩ ⟨x', hx'⟩
    refine disjoint_range_iff.1 (disjoint_slot f (fun h => hne (Subtype.ext h)) i.2 i'.2) x x'
      ((congrArg (fun g => Hom.toContinuousMap g x) (ha i).symm).trans
        ((congrArg (Hom.toContinuousMap ((R l).incl j)) hx').symm.trans
          (congrArg (fun g => Hom.toContinuousMap g x') (ha i'))))
  have hqe : q ≫ (R l).incl j = e := hc.hom_ext fun i => by
    rw [← Category.assoc, hq i, ha i, hce i]
  obtain ⟨p, hp⟩ := hmin l K e j q hqe
  have := (R l).mono j
  exact ⟨p, fun i => (cancel_mono ((R l).incl j)).1 ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hp).trans ((ht i).trans (ha i).symm))), hp⟩

variable (hmin : IsMinimal R)

/-- The morphism of a member to the union in the member it is sent to. -/
def memberToRep (l : Fin X.1) (i : Over D f l) :
    D.1.2 i.1 ⟶ ((R l).obj (memberRep R D f l)).1 :=
  (exists_toMemberRep R D f hmin l).choose i

theorem memberToRep_incl (l : Fin X.1) (i : Over D f l) :
    memberToRep R D f hmin l i ≫ (R l).incl (memberRep R D f l) = slot f i.2 :=
  (exists_toMemberRep R D f hmin l).choose_spec.1 i

theorem exists_toFamRep :
    ∃ t : D.1 ⟶ (repsFam R (memberRep R D f)).1, Fam.Hom.index t = Fam.Hom.index f ∧
      ∀ i l (h : Fam.Hom.index f i = some l) (ht : Fam.Hom.index t i = some l),
        slot t ht = memberToRep R D f hmin l ⟨i, h⟩ := by
  let α : Fin D.1.1 → Option (Fin (repsFam R (memberRep R D f)).1.1) :=
    Fam.Hom.index (X := D.1) (Y := X) f
  refine exists_hom_of_slots (X := D.1) (Y := (repsFam R (memberRep R D f)).1) α
    (fun i l (h : Fam.Hom.index f i = some l) => memberToRep R D f hmin l ⟨i, h⟩)
    (fun i l h => Surface.Hom.injective _) fun i i' hne l h h' => ?_
  refine disjoint_left.2 ?_
  rintro y ⟨x, rfl⟩ ⟨x', hx'⟩
  exact disjoint_range_iff.1 (disjoint_slot f hne h h') x x'
    ((congrArg (fun g => Hom.toContinuousMap g x)
      (memberToRep_incl R D f hmin l ⟨i, h⟩).symm).trans
        ((congrArg (Hom.toContinuousMap ((R l).incl (memberRep R D f l))) hx').symm.trans
          (congrArg (fun g => Hom.toContinuousMap g x')
            (memberToRep_incl R D f hmin l ⟨i', h'⟩))))

/-- The morphism of a family to the unions in the members. -/
def toFamRep : D.1 ⟶ (repsFam R (memberRep R D f)).1 :=
  (exists_toFamRep R D f hmin).choose

theorem index_toFamRep : Fam.Hom.index (toFamRep R D f hmin) = Fam.Hom.index f :=
  (exists_toFamRep R D f hmin).choose_spec.1

theorem slot_toFamRep (i : Fin D.1.1) (l : Fin X.1) (h : Fam.Hom.index f i = some l)
    (ht : Fam.Hom.index (toFamRep R D f hmin) i = some l) :
    slot (toFamRep R D f hmin) ht = memberToRep R D f hmin l ⟨i, h⟩ :=
  (exists_toFamRep R D f hmin).choose_spec.2 i l h ht

theorem index_comp_memberwise {W : SurfFam.{w}} {A B : Fin X.1 → Surface.{w + 1} false}
    (g : W ⟶ withMembers X A) (p : ∀ l, A l ⟶ B l) (i : Fin W.1) :
    Fam.Hom.index (g ≫ memberwise p) i = Fam.Hom.index g i :=
  (Fam.Hom.index_comp _ _ i).trans (by
    rw [index_memberwise]
    cases Fam.Hom.index g i <;> rfl)

theorem toFamRep_incl : toFamRep R D f hmin ≫ repsIncl R (memberRep R D f) = f := by
  have hidx : Fam.Hom.index (toFamRep R D f hmin ≫ repsIncl R (memberRep R D f)) =
      Fam.Hom.index f := funext fun i =>
    (index_comp_memberwise (toFamRep R D f hmin) (fun l => (R l).incl (memberRep R D f l)) i).trans
      (congrFun (index_toFamRep R D f hmin) i)
  refine hom_ext_slots hidx fun i l hF hG => ?_
  refine (slot_comp _ _ ((congrFun (index_toFamRep R D f hmin) i).trans hG)
    (congrFun (index_memberwise fun l => (R l).incl (memberRep R D f l)) l) hF).trans ?_
  rw [slot_toFamRep R D f hmin i l hG]
  refine (congrArg (memberToRep R D f hmin l ⟨i, hG⟩ ≫ ·) (slot_memberwise _ l _)).trans ?_
  exact memberToRep_incl R D f hmin l ⟨i, hG⟩

variable {D}

theorem exists_famRepHom {D' : DiskFam.{w}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ X)
    (w : a ≫ f' = f) :
    ∃ p : (repsFam R (memberRep R D f)).1 ⟶ (repsFam R (memberRep R D' f')).1,
      toFamRep R D f hmin ≫ p = a ≫ toFamRep R D' f' hmin ∧
        p ≫ repsIncl R (memberRep R D' f') = repsIncl R (memberRep R D f) := by
  have hstep : ∀ (l : Fin X.1) (i : Over D f l), ∃ m, Fam.Hom.index a i.1 = some m ∧
      Fam.Hom.index f' m = some l := fun l i => by
    exact Option.bind_eq_some_iff.1 ((Fam.Hom.index_comp a f' i.1).symm.trans
      ((congrArg (Fam.Hom.index · i.1) w).trans i.2))
  choose m hm hm' using hstep
  have hchoice : ∀ l, ∃ p : ((R l).obj (memberRep R D f l)).1 ⟶
      ((R l).obj (memberRep R D' f' l)).1,
      (∀ i, memberToRep R D f hmin l i ≫ p =
        slot a (hm l i) ≫ memberToRep R D' f' hmin l ⟨m l i, hm' l i⟩) ∧
        p ≫ (R l).incl _ = (R l).incl _ := fun l =>
    (exists_toMemberRep R D f hmin l).choose_spec.2 _
      (fun i => slot a (hm l i) ≫ memberToRep R D' f' hmin l ⟨m l i, hm' l i⟩) fun i => by
        rw [Category.assoc, memberToRep_incl,
          ← slot_comp a f' (hm l i) (hm' l i) ((congrArg (Fam.Hom.index · i.1) w).trans i.2)]
        exact slot_congr w _ i.2
  choose p hp hpi using hchoice
  refine ⟨memberwise p, ?_, (memberwise_comp _ _).trans (congrArg memberwise (funext hpi))⟩
  have hidx : ∀ i, Fam.Hom.index (a ≫ toFamRep R D' f' hmin) i = Fam.Hom.index f i := fun i => by
    rw [Fam.Hom.index_comp, index_toFamRep, ← Fam.Hom.index_comp]
    exact congrArg (Fam.Hom.index · i) w
  refine hom_ext_slots (funext fun i => (index_comp_memberwise (toFamRep R D f hmin) p i).trans
    ((congrFun (index_toFamRep R D f hmin) i).trans (hidx i).symm)) fun i l hF hG => ?_
  have hi : Fam.Hom.index f i = some l := (hidx i).symm.trans hG
  refine (slot_comp _ _ ((congrFun (index_toFamRep R D f hmin) i).trans hi)
    (congrFun (index_memberwise p) l) hF).trans ?_
  rw [slot_memberwise, slot_toFamRep R D f hmin i l hi, hp l ⟨i, hi⟩]
  have hm'' := (congrFun (index_toFamRep R D' f' hmin) _).trans (hm' l ⟨i, hi⟩)
  refine Eq.trans ?_ (slot_comp a _ (hm l ⟨i, hi⟩) hm'' hG).symm
  exact congrArg (slot a (hm l ⟨i, hi⟩) ≫ ·)
    (slot_toFamRep R D' f' hmin _ l (hm' l ⟨i, hi⟩) hm'').symm

variable (D) in
/-- Minimal representatives at the members give representatives over the family. -/
def familyRepresentatives :
    DiskFunctor.Representatives (FamPseudo.HasMembers (Surface.IsDiskUnion false)) X
      (∀ l, J l) where
  obj := repsFam R
  incl := repsIncl R
  mono _ := mono_memberwise _
  rep D f := memberRep R D f
  toRep D f := toFamRep R D f hmin
  toRep_incl D f := toFamRep_incl R D f hmin
  exists_repHom a f' f w := exists_famRepHom R f hmin a f' w

end Representatives

end FactorizationHomology.Bridge

end
