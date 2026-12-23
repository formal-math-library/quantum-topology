/-
The nerve of a functor on nonempty finite sets that takes gluing to pushouts.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.CechLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Nerve
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# The nerve of a functor of algebras on nonempty finite sets

A functor from nonempty finite sets to algebras over `k`, with value `k` at the empty set, is a
nerve of rings.  It is the nerve of an affine groupoid when gluing of index sets along a point
gives pushouts and the second vertex of two points is flat.

## Main definitions and results

* `DerivedGeometry.SupportConditions.levelNerve`: the nerve, with `levelNerveIso` at nonempty
  sets.
* `DerivedGeometry.SupportConditions.isGroupoidNerve_levelNerve`.
-/

universe u

open CategoryTheory Limits FintypeCat
open DerivedGeometry.tuplePower (Index)

noncomputable section

namespace CommAlgCat

variable {k : Type u} [CommRing k]

/-- Pushouts of algebras are pushouts of rings. -/
theorem isPushout_forget₂ {R S S' T : CommAlgCat.{u} k} {a : R ⟶ S} {b : R ⟶ S'} {i : S ⟶ T}
    {j : S' ⟶ T} (h : IsPushout a b i j) :
    IsPushout ((forget₂ (CommAlgCat.{u} k) CommRingCat).map a) ((forget₂ _ _).map b)
      ((forget₂ _ _).map i) ((forget₂ _ _).map j) := by
  have comm : ((forget₂ (CommAlgCat.{u} k) CommRingCat).map a) ≫ (forget₂ _ _).map i =
      (forget₂ _ _).map b ≫ (forget₂ _ _).map j := by
    rw [← Functor.map_comp, ← Functor.map_comp, h.w]
  have key : ∀ (X : CommRingCat.{u}) (f : CommRingCat.of S ⟶ X) (g : CommRingCat.of S' ⟶ X),
      (forget₂ (CommAlgCat.{u} k) CommRingCat).map a ≫ f = (forget₂ _ _).map b ≫ g →
        ∃! m : CommRingCat.of T ⟶ X,
          (forget₂ (CommAlgCat.{u} k) CommRingCat).map i ≫ m = f ∧
            (forget₂ (CommAlgCat.{u} k) CommRingCat).map j ≫ m = g := by
    intro X f g hfg
    let _ : Algebra k X := (f.hom.comp (algebraMap k S)).toAlgebra
    let B : CommAlgCat.{u} k := CommAlgCat.of k X
    have hcomm : ∀ r : k, g.hom (algebraMap k S' r) = f.hom (algebraMap k S r) := fun r => by
      rw [← b.hom.commutes r, ← a.hom.commutes r]
      exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom hfg) (algebraMap k R r)).symm
    let f' : S ⟶ B := CommAlgCat.ofHom ({ f.hom with commutes' := fun r => rfl } : S →ₐ[k] X)
    let g' : S' ⟶ B := CommAlgCat.ofHom ({ g.hom with commutes' := hcomm } : S' →ₐ[k] X)
    have hfg' : a ≫ f' = b ≫ g' := CommAlgCat.hom_ext (AlgHom.ext fun x =>
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom hfg) x)
    refine ⟨(forget₂ (CommAlgCat.{u} k) CommRingCat).map (h.desc f' g' hfg'), ⟨?_, ?_⟩, ?_⟩
    · exact congrArg (forget₂ (CommAlgCat.{u} k) CommRingCat).map (h.inl_desc f' g' hfg')
    · exact congrArg (forget₂ (CommAlgCat.{u} k) CommRingCat).map (h.inr_desc f' g' hfg')
    · rintro m ⟨hm₁, hm₂⟩
      let m' : T ⟶ B := CommAlgCat.ofHom ({ m.hom with
        commutes' := fun r => by
          refine (congrArg m.hom (i.hom.commutes r)).symm.trans ?_
          exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm₁) _ } : T →ₐ[k] X)
      have h₁ : i ≫ m' = f' := CommAlgCat.hom_ext (AlgHom.ext fun x =>
        RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm₁) x)
      have h₂ : j ≫ m' = g' := CommAlgCat.hom_ext (AlgHom.ext fun x =>
        RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm₂) x)
      have e : m' = h.desc f' g' hfg' :=
        h.hom_ext (h₁.trans (h.inl_desc _ _ _).symm) (h₂.trans (h.inr_desc _ _ _).symm)
      exact congrArg (forget₂ (CommAlgCat.{u} k) CommRingCat).map e
  exact ⟨⟨comm⟩, ⟨PushoutCocone.IsColimit.mk comm
    (fun s => (key s.pt s.inl s.inr s.condition).choose)
    (fun s => (key s.pt s.inl s.inr s.condition).choose_spec.1.1)
    (fun s => (key s.pt s.inl s.inr s.condition).choose_spec.1.2)
    (fun s m h₁ h₂ => (key s.pt s.inl s.inr s.condition).choose_spec.2 m ⟨h₁, h₂⟩)⟩⟩

end CommAlgCat

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [CommRing k] (V : Index ⥤ CommAlgCat.{u} k)

open Classical in
/-- The algebra at a finite set: the ground ring at the empty one. -/
def levelObj (S : FintypeCat.{0}) : CommAlgCat.{u} k :=
  if h : Nonempty S then V.obj ⟨S, h⟩ else CommAlgCat.of k k

/-- The algebra at a nonempty set is the given one. -/
def levelObjIso (S : FintypeCat.{0}) (h : Nonempty S) : levelObj V S ≅ V.obj ⟨S, h⟩ :=
  eqToIso (dif_pos h)

/-- The algebra at the empty set is the ground ring. -/
theorem levelObj_of_not_nonempty (S : FintypeCat.{0}) (h : ¬Nonempty S) :
    levelObj V S = CommAlgCat.of k k :=
  dif_neg h

open Classical in
/-- The map of algebras of a map of finite sets. -/
def levelObjMap {S T : FintypeCat.{0}} (φ : S ⟶ T) : levelObj V S ⟶ levelObj V T :=
  if h : Nonempty S then
    (levelObjIso V S h).hom ≫ V.map (ObjectProperty.homMk φ) ≫
      (levelObjIso V T (h.map φ)).inv
  else eqToHom (levelObj_of_not_nonempty V S h) ≫ CommAlgCat.ofHom (Algebra.ofId k (levelObj V T))

/-- The map of algebras out of the empty set is the structure map. -/
theorem levelObjMap_of_not_nonempty {S T : FintypeCat.{0}} (φ : S ⟶ T) (h : ¬Nonempty S) :
    levelObjMap V φ = eqToHom (levelObj_of_not_nonempty V S h) ≫
      CommAlgCat.ofHom (Algebra.ofId k (levelObj V T)) :=
  dif_neg h

/-- The functor of algebras on all finite sets. -/
def levelAlgebras : FintypeCat.{0} ⥤ CommAlgCat.{u} k where
  obj := levelObj V
  map := levelObjMap V
  map_id S := by
    by_cases h : Nonempty S
    · rw [levelObjMap, dif_pos h,
        show (ObjectProperty.homMk (𝟙 S) : (⟨S, h⟩ : Index) ⟶ ⟨S, h.map (𝟙 S)⟩) = 𝟙 _ from rfl,
        V.map_id, Category.id_comp, Iso.hom_inv_id]
    · rw [levelObjMap_of_not_nonempty V (𝟙 S) h]
      have key : ∀ {X : CommAlgCat.{u} k} (e : X = CommAlgCat.of k k),
          eqToHom e ≫ CommAlgCat.ofHom (Algebra.ofId k X) = 𝟙 X := by
        rintro _ rfl
        exact CommAlgCat.hom_ext (Subsingleton.elim _ _)
      exact key (levelObj_of_not_nonempty V S h)
  map_comp {S T R} φ ψ := by
    by_cases h : Nonempty S
    · rw [levelObjMap, levelObjMap, levelObjMap, dif_pos h, dif_pos h,
        dif_pos (h.map φ : Nonempty T), Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← Category.assoc (V.map _) (V.map _), ← V.map_comp]
      rfl
    · rw [levelObjMap_of_not_nonempty V (φ ≫ ψ) h, levelObjMap_of_not_nonempty V φ h,
        Category.assoc]
      exact congrArg (eqToHom _ ≫ ·) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- The nerve of rings. -/
def levelNerve : FintypeCat.{0} ⥤ CommRingCat.{u} :=
  levelAlgebras V ⋙ forget₂ _ _

/-- The ring at a nonempty set is the given one. -/
def levelNerveIso (S : Index) :
    (levelNerve V).obj S.1 ≅ (forget₂ (CommAlgCat.{u} k) CommRingCat).obj (V.obj S) :=
  (forget₂ (CommAlgCat.{u} k) CommRingCat).mapIso (levelObjIso V S.1 S.2)

/-- The maps between nonempty sets are the given ones. -/
theorem levelNerve_map {S T : Index} (φ : S ⟶ T) :
    (levelNerve V).map φ.hom =
      (levelNerveIso V S).hom ≫ (forget₂ (CommAlgCat.{u} k) CommRingCat).map (V.map φ) ≫
        (levelNerveIso V T).inv := by
  change (forget₂ (CommAlgCat.{u} k) CommRingCat).map (levelObjMap V φ.hom) = _
  rw [levelObjMap, dif_pos S.2, Functor.map_comp, Functor.map_comp]
  rfl

/-- A ground ring element maps to itself. -/
theorem levelNerve_map_algebraMap {S T : FintypeCat.{0}} (φ : S ⟶ T) (r : k) :
    (levelNerve V).map φ (algebraMap k (levelObj V S) r) = algebraMap k (levelObj V T) r :=
  ((levelAlgebras V).map φ).hom.commutes r

/-- Gluing of index sets along a point gives pushouts of algebras. -/
def GluesAlongPoints : Prop :=
  ∀ {R S S' T : Index} [Subsingleton R.1] (a : R ⟶ S) (b : R ⟶ S') (i : S ⟶ T) (j : S' ⟶ T),
    a.hom ≫ i.hom = b.hom ≫ j.hom → (∀ t, (∃ s, i.hom s = t) ∨ ∃ s, j.hom s = t) →
    (∀ s₁ s₂, i.hom s₁ = i.hom s₂ → s₁ = s₂) → (∀ s₁ s₂, j.hom s₁ = j.hom s₂ → s₁ = s₂) →
    (∀ s s', i.hom s = j.hom s' → ∃ r, a.hom r = s ∧ b.hom r = s') →
      IsPushout (V.map a) (V.map b) (V.map i) (V.map j)

variable {V}

/-- Gluing gives pushouts of rings. -/
theorem GluesAlongPoints.isPushout (hV : GluesAlongPoints V) {R S S' T : FintypeCat.{0}}
    (hR : Nonempty R) [Subsingleton R] (a : R ⟶ S) (b : R ⟶ S') (i : S ⟶ T) (j : S' ⟶ T)
    (w : a ≫ i = b ≫ j) (hcover : ∀ t, (∃ s, i s = t) ∨ ∃ s, j s = t)
    (hi : ∀ s₁ s₂, i s₁ = i s₂ → s₁ = s₂) (hj : ∀ s₁ s₂, j s₁ = j s₂ → s₁ = s₂)
    (hmeet : ∀ s s', i s = j s' → ∃ r, a r = s ∧ b r = s') :
    IsPushout ((levelNerve V).map a) ((levelNerve V).map b) ((levelNerve V).map i)
      ((levelNerve V).map j) := by
  let R' : Index := ⟨R, hR⟩
  let S₁ : Index := ⟨S, hR.map a⟩
  let S₂ : Index := ⟨S', hR.map b⟩
  let T' : Index := ⟨T, (hR.map a).map i⟩
  have : Subsingleton R'.1 := ‹Subsingleton R›
  have h := CommAlgCat.isPushout_forget₂ (hV (R := R') (S := S₁) (S' := S₂) (T := T')
    (ObjectProperty.homMk a) (ObjectProperty.homMk b) (ObjectProperty.homMk i)
    (ObjectProperty.homMk j) w hcover hi hj hmeet)
  refine h.of_iso (levelNerveIso V R').symm (levelNerveIso V S₁).symm (levelNerveIso V S₂).symm
    (levelNerveIso V T').symm ?_ ?_ ?_ ?_
  all_goals
    simp only [Iso.symm_hom]
    first
      | (rw [show a = (ObjectProperty.homMk a : R' ⟶ S₁).hom from rfl, levelNerve_map]; simp)
      | (rw [show b = (ObjectProperty.homMk b : R' ⟶ S₂).hom from rfl, levelNerve_map]; simp)
      | (rw [show i = (ObjectProperty.homMk i : S₁ ⟶ T').hom from rfl, levelNerve_map]; simp)
      | (rw [show j = (ObjectProperty.homMk j : S₂ ⟶ T').hom from rfl, levelNerve_map]; simp)

/-- Gluing makes the level nerve the nerve of a groupoid, if one vertex of two points is flat. -/
theorem isGroupoidNerve_levelNerve (hV : GluesAlongPoints V)
    (hflat : ((levelNerve V).map (vertex (1 : of (Fin 2)))).hom.Flat) :
    IsGroupoidNerve (levelNerve V) := by
  classical
  have hflat₀ : ((levelNerve V).map (vertex (0 : of (Fin 2)))).hom.Flat := by
    let σ : of (Fin 2) ≅ of (Fin 2) := FintypeCat.equivEquivIso (Equiv.swap 0 1)
    rw [show vertex (0 : of (Fin 2)) = vertex (1 : of (Fin 2)) ≫ σ.hom from
      FintypeCat.hom_ext _ _ fun _ => rfl, Functor.map_comp, CommRingCat.hom_comp]
    exact hflat.comp (RingHom.Flat.of_bijective
      ((levelNerve V).mapIso σ).commRingCatIsoToRingEquiv.bijective)
  refine ⟨fun S s => ?_, fun S T s => ?_⟩
  · induction hn : Nat.card S using Nat.strong_induction_on generalizing S with
    | _ n ih =>
    obtain hS | ⟨s', hs'⟩ : (∀ a : S, a = s) ∨ ∃ a : S, a ≠ s :=
      (em (∃ a : S, a ≠ s)).symm.imp_left (fun h a => by simpa using fun ha => h ⟨a, ha⟩)
    · have : IsIso (vertex s) := ⟨FintypeCat.homMk fun _ => PUnit.unit,
        FintypeCat.hom_ext _ _ fun _ => rfl, FintypeCat.hom_ext _ _ fun a => (hS a).symm⟩
      exact RingHom.Flat.of_bijective
        (asIso ((levelNerve V).map (vertex s))).commRingCatIsoToRingEquiv.bijective
    · let S' : FintypeCat.{0} := FintypeCat.of {a : S // a ≠ s'}
      let s₀ : S' := ⟨s, Ne.symm hs'⟩
      let i : S' ⟶ S := homMk Subtype.val
      let j : of (Fin 2) ⟶ S := homMk (![s, s'] : Fin 2 → S)
      have hflat' : ((levelNerve V).map (vertex s₀)).hom.Flat :=
        ih _ (hn ▸ Finite.card_subtype_lt (p := fun a => a ≠ s') (x := s') (by simp)) S' s₀ rfl
      have : Subsingleton point := ⟨fun _ _ => rfl⟩
      have sq := hV.isPushout (R := point) ⟨PUnit.unit⟩ (vertex s₀) (vertex (0 : of (Fin 2))) i j
        (FintypeCat.hom_ext _ _ fun _ => rfl)
        (fun t => by
          by_cases ht : t = s'
          · exact Or.inr ⟨1, ht.symm⟩
          · exact Or.inl ⟨⟨t, ht⟩, rfl⟩)
        (fun _ _ h => Subtype.ext h)
        (fun (x y : Fin 2) h => by
          fin_cases x <;> fin_cases y <;> first
            | rfl
            | exact absurd h hs'
            | exact absurd h (Ne.symm hs'))
        (fun x (y : Fin 2) h => by
          fin_cases y
          · exact ⟨PUnit.unit, Subtype.ext h.symm, rfl⟩
          · exact absurd h x.2)
      rw [show vertex s = vertex s₀ ≫ i from FintypeCat.hom_ext _ _ fun _ => rfl,
        Functor.map_comp, CommRingCat.hom_comp]
      exact hflat'.comp
        (MorphismProperty.of_isPushout (P := CommRingCat.flat) sq hflat₀)
  · have : Subsingleton point := ⟨fun _ _ => rfl⟩
    refine hV.isPushout (R := point) ⟨PUnit.unit⟩ _ _ _ _ (FintypeCat.hom_ext _ _ fun _ => rfl)
      (fun t => ?_) ?_ ?_ ?_
    · obtain x | y := t
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨Sum.inr y, rfl⟩
    · exact fun _ _ h => Sum.inl_injective h
    · rintro (_ | _) (_ | _) h
      · rfl
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact congrArg Sum.inr (Sum.inr_injective h)
    · rintro x (_ | _) h
      · exact ⟨PUnit.unit, (Sum.inl_injective h).symm, rfl⟩
      · exact absurd h Sum.inl_ne_inr

end DerivedGeometry.SupportConditions
