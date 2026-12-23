/-
The comparisons of values along covers have universal coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FusionColimit
import Canon.Bridge.Proofs.FactorizationHomology.Families.SelectedColimit
import Canon.Bridge.Proofs.FactorizationHomology.Families.SymMon

/-!
# Values along covers

* `isUniversal_of_isZeroCat`: a functor of several variables, one of them in a zero category, to a
  zero category is universal.
* `FamPseudo.isUniversalHom_of_isCoverHom`: a morphism of the values at the members over a
  morphism that covers, compatible with the cocones, has universal coordinates.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor OperadicNerve Surface

theorem IsZeroCat.isCocontinuousLinear {k : Type w} [CommRing k] {D : Pr.{w, w, w + 1} k}
    (hD : IsZeroCat D.carrier) {A : Pr.{w, w, w + 1} k} (Φ : A.carrier ⥤ D.carrier) :
    Canon.IsCocontinuousLinear k Φ := by
  have := hD.additive Φ
  exact ⟨hD.additive Φ, hD.linear Φ, hD.preservesColimits Φ⟩

/-- A functor of several variables, one of them in a zero category, to a zero category is
universal. -/
theorem isUniversal_of_isZeroCat {k : Type w} [CommRing k] {J : Type} [DecidableEq J] [Finite J]
    (C : J → Pr.{w, w, w + 1} k) {i : J} (hi : IsZeroCat (C i).carrier)
    {D : Pr.{w, w, w + 1} k} (hD : IsZeroCat D.carrier)
    (T : (∀ j, (C j).carrier) ⥤ D.carrier) :
    IsUniversal (piTests fun j => idTests (C j)) (idTests D) T := by
  have hlin : ∀ {E : Pr.{w, w, w + 1} k} {G : D.carrier ⥤ E.carrier},
      IsTested (idTests D) G → IsTested (piTests fun j => idTests (C j)) (T ⋙ G) := fun hG =>
    isTested_pi_iff.2 fun j x => isTested_id_iff.2 (by
      obtain ⟨h₁, h₂, h₃⟩ := isTested_id_iff.1 hG
      obtain ⟨h₁', h₂', h₃'⟩ := hD.isCocontinuousLinear (single x j ⋙ T)
      refine isCocontinuousLinear_of_iso (Functor.associator _ _ _) ⟨?_, ?_, ?_⟩ <;>
        infer_instance)
  have hzero : ∀ {E : Pr.{w, w, w + 1} k} {F : (∀ j, (C j).carrier) ⥤ E.carrier},
      IsTested (piTests fun j => idTests (C j)) F → ∀ x, IsZero (F.obj x) := fun {E F} hF x => by
    obtain ⟨h₁, -, -⟩ := isTested_multi_iff.1 hF i x
    have hx : IsZero (x i) := (IsZero.iff_id_eq_zero _).2 ((hi.subsingleton_hom _ _).elim _ _)
    have h := Functor.map_isZero (single x i ⋙ F) hx
    have e : (single x i).obj (x i) = x := single_obj_apply_self x i
    rwa [Functor.comp_obj, e] at h
  obtain ⟨x⟩ : Nonempty (∀ j, (C j).carrier) := ⟨fun j => (nonempty_carrier (C j)).some⟩
  have hobj : ∀ y, T.obj x = y := fun y => hD.subsingleton.elim _ _
  refine ⟨hlin, fun {E G G'} hG hG' => ⟨fun η η' _ => NatTrans.ext (funext fun y => ?_),
    fun τ => ?_⟩, fun {E F} hF => ?_⟩
  · obtain rfl := hobj y
    exact (hzero (hlin hG) x).eq_of_src _ _
  · have hz : ∀ y, IsZero (G.obj y) := fun y => hobj y ▸ hzero (hlin hG) x
    exact ⟨{ app := fun y => (hz y).to_ _, naturality := fun y _ _ => (hz y).eq_of_src _ _ },
      NatTrans.ext (funext fun y => (hz _).eq_of_src _ _)⟩
  · obtain ⟨y⟩ := nonempty_carrier (C i)
    let I : D.carrier ⥤ (C i).carrier := (Functor.const _).obj y
    obtain ⟨h₁, h₂, h₃⟩ := isTested_multi_iff.1 hF i x
    obtain ⟨h₁', h₂', h₃'⟩ := hi.isCocontinuousLinear I
    refine ⟨I ⋙ single x i ⋙ F, isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩,
      ⟨NatIso.ofComponents (fun z => (hzero hF _).iso (hzero hF z))
        fun {z z'} u => (hzero hF _).eq_of_src _ _⟩⟩

namespace FamPseudo

open DiskFunctor.PathCocone

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} (hV : V.HasProjections) (hF : V.IsFusing)
  {X Y : SurfFam.{w}} (mX : ∀ i, V.Member (X.2 i)) (mY : ∀ j, V.Member (Y.2 j)) {F : X ⟶ Y}
  {g : valueFam mX ⟶ valueFam mY}

variable (j : Fin Y.1) {n : ℕ} (σ : Fin n ≃ {i : Fin X.1 // Fam.Hom.index F i = some j})

omit [CommRing k] in
theorem injective_val_equiv : Function.Injective fun l => (σ l).1 :=
  Subtype.val_injective.comp σ.injective

/-- The members sent to a member, to its one-member family. -/
abbrev partHom : subFam X (fun l => (σ l).1) ⟶ surfSingle (Y.2 j) :=
  subIn (injective_val_equiv j σ) ≫ F ≫ inertHom Y j

theorem index_partHom (l : Fin n) : Fam.Hom.index (partHom j σ) l = some (0 : Fin 1) := by
  rw [Fam.Hom.index_comp, index_subIn, Option.bind_some, Fam.Hom.index_comp, (σ l).2,
    Option.bind_some]
  exact index_inertHom_self Y j

theorem slot_partHom (l : Fin n) :
    slot (partHom j σ) (index_partHom j σ l) = slot F (σ l).2 := by
  have h₂ : Fam.Hom.index (F ≫ inertHom Y j) (σ l).1 = some (0 : Fin 1) := by
    rw [Fam.Hom.index_comp, (σ l).2, Option.bind_some]
    exact index_inertHom_self Y j
  rw [slot_comp (subIn (injective_val_equiv j σ)) (F ≫ inertHom Y j)
    (index_subIn (injective_val_equiv j σ) l) h₂, slot_comp F (inertHom Y j) (σ l).2
      (index_inertHom_self Y j) h₂, slot_inertHom]
  exact (congrArg₂ (· ≫ ·) ((slot_selectHom _ _ _ (index_subIn (injective_val_equiv j σ) l)).trans
    (eqToHom_refl _ _)) (Category.comp_id _)).trans (Category.id_comp _)

theorem isCover_partHom (hc : IsCoverHom F) :
    IsCover fun l => slot (partHom j σ) (index_partHom j σ l) := by
  simp only [slot_partHom]
  refine ⟨fun l l' hne => (hc j).disjoint fun h => hne (σ.injective h), fun y => ?_⟩
  obtain ⟨i, x, hx⟩ := (hc j).exists_eq y
  obtain ⟨l, rfl⟩ := σ.surjective i
  exact ⟨l, x, hx⟩

variable (hg : PrOp.Fam.Hom.index g = Fam.Hom.index F)
  (e : (familyCocone mX).postcomp (PrOp.Fam.Hom.functor g) ≅ (familyCocone mY).precomp F)

/-- The coordinate of the comparison at a member, on the members sent to it. -/
def partIso {T : (valueFam (X := subFam X fun l => (σ l).1) fun l => mX (σ l).1).total ⥤
      (mY j).value.carrier}
    (θ : subEval mX (ι := fun l => (σ l).1) ⋙ T ≅
      PrOp.Fam.Hom.functor g ⋙ Pi.eval (fun j => (valueFam mY).cat j) j) :
    (familyCocone (X := subFam X fun l => (σ l).1) fun l => mX (σ l).1).postcomp T ≅
      (mY j).lift.precomp (partHom j σ) :=
  postcompMapIso (subCoconeIso mX (injective_val_equiv j σ)).symm T ≪≫
    (postcompPrecomp _ _ _).symm ≪≫
    precompMapIso (postcompComp (familyCocone mX) _ T ≪≫ whiskerIso (familyCocone mX) θ ≪≫
      (postcompComp (familyCocone mX) _ _).symm ≪≫ postcompMapIso e _ ≪≫
      (postcompPrecomp (familyCocone mY) F _).symm ≪≫
      precompMapIso (piEval (fun j => (mY j).lift.precomp (inertHom Y j)) j) F ≪≫
      (precompComp (mY j).lift F (inertHom Y j) _ rfl).symm)
      (subIn (injective_val_equiv j σ)) ≪≫
    (precompComp (mY j).lift (subIn (injective_val_equiv j σ)) (F ≫ inertHom Y j) _ rfl).symm

include hV hF hg e in
/-- A morphism of the values over a morphism that covers, compatible with the cocones of the
members, has universal coordinates. -/
theorem isUniversalHom_of_isCoverHom (hc : IsCoverHom F) : IsUniversalHom g := by
  choose G hG hGeq using fun j => exists_coord g hg j
  refine isUniversalHom_of_coord g hg G (fun j => ?_) fun j => ⟨eqToIso (hGeq j)⟩
  let A := fun i : {i : Fin X.1 // Fam.Hom.index F i = some j} => (valueFam mX).cat i.1
  by_cases hs : ∀ i : {i : Fin X.1 // Fam.Hom.index F i = some j}, Small.{w} (X.2 i.1)
  · obtain ⟨n, σ, -⟩ : ∃ (n : ℕ) (_ : Fin n ≃ {i : Fin X.1 // Fam.Hom.index F i = some j}), True :=
      ⟨_, (Fintype.equivFin _).symm, trivial⟩
    have : ∀ l, Small.{w} ((subFam X fun l => (σ l).1).2 l) := fun l => hs (σ l)
    let Q := Pi.equivalenceOfEquiv A σ
    let T := Q.functor ⋙ G j
    have c : Pi.comap A σ ⋙ T ≅ G j :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight Q.counitIso (G j) ≪≫
        Functor.leftUnitor _
    have hT : IsCocontinuousMultilinear k T :=
      (isTested_multi_iff (C := fun l => (mX (σ l).1).value)).1
        ((isTested_comap_iff σ (𝔸 := A) fun i => idTests (mX i.1).value).2
          (((isTested_multi_iff (C := fun i : {i : Fin X.1 // Fam.Hom.index F i = some j} =>
            (mX i.1).value)).2 (hG j)).of_iso c.symm))
    have hu := isUniversal_of_cover (W := subFam X fun l => (σ l).1) (Φ := partHom j σ) hV hF
      (index_partHom j σ) (isCover_partHom j σ hc) (fun l => mX (σ l).1) (mY j) hT
      (partIso mX mY j σ e (show subEval mX (ι := fun l => (σ l).1) ⋙ T ≅ _ from
        Functor.isoWhiskerLeft (Pi.comap (fun i => (valueFam mX).cat i) Subtype.val) c ≪≫
          eqToIso (hGeq j).symm))
    exact ((IsUniversal.of_equivalence Q.symm fun D' H =>
      isTested_comap_iff σ (𝔸 := A) fun i => idTests (mX i.1).value).comp hu).of_iso c
  · obtain ⟨i, hi⟩ := not_forall.1 hs
    exact isUniversal_of_isZeroCat
      (fun i : {i : Fin X.1 // Fam.Hom.index F i = some j} => (mX i.1).value) (i := i)
      ((mX i.1).isZeroCat hi) ((mY j).isZeroCat (isLargeSurface_of_hom (slot F i.2) hi)) (G j)

end FamPseudo

end FactorizationHomology.Bridge

end
