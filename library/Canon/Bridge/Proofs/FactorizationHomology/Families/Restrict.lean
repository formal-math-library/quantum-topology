/-
Cocones that only see some of the members of a family.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.MultiOn
import Canon.Bridge.Proofs.FactorizationHomology.Families.Squares

/-!
# Dropping the members a cocone does not see

* `restrictHom X P`: the endomorphism of a family that keeps the members with `P`.
* `FamPseudo.restrictCell`: it acts by the identity on these members.
* `FamPseudo.restrictIso`: a cocone whose legs only see the members sent to members with `P` is
  its composite with `restrictHom X P`.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open OperadicNerve Surface

variable {X Y : SurfFam.{w}}

theorem exists_restrictHom (X : SurfFam.{w}) (P : Fin X.1 → Prop) :
    ∃ e : X ⟶ X, (∀ i, P i → Fam.Hom.index e i = some i) ∧
      (∀ i, ¬ P i → Fam.Hom.index e i = none) ∧
      ∀ i (h : Fam.Hom.index e i = some i), slot e h = 𝟙 (X.2 i) := by
  classical
  have hα : ∀ {i j : Fin X.1}, (if P i then some i else none) = some j → i = j := fun {i j} h => by
    by_cases hi : P i
    · exact Option.some_injective _ ((if_pos hi).symm.trans h)
    · exact absurd ((if_neg hi).symm.trans h).symm (Option.some_ne_none j)
  obtain ⟨e, he, hs⟩ := exists_hom_of_slots (X := X) (Y := X)
    (fun i => if P i then some i else none) (fun i j h => eqToHom (congrArg X.2 (hα h)))
    (fun i j h => Surface.Hom.injective _)
    fun i i' hne j h h' => absurd ((hα h).trans (hα h').symm) hne
  refine ⟨e, fun i hi => (congrFun he i).trans (if_pos hi),
    fun i hi => (congrFun he i).trans (if_neg hi), fun i h => ?_⟩
  exact (hs i i ((congrFun he i).symm.trans h) h).trans (eqToHom_refl _ _)

/-- The endomorphism of a family that keeps the members with the property. -/
def restrictHom (X : SurfFam.{w}) (P : Fin X.1 → Prop) : X ⟶ X :=
  (exists_restrictHom X P).choose

theorem index_restrictHom {P : Fin X.1 → Prop} {i : Fin X.1} (hi : P i) :
    Fam.Hom.index (restrictHom X P) i = some i :=
  (exists_restrictHom X P).choose_spec.1 i hi

theorem index_restrictHom_of_not {P : Fin X.1 → Prop} {i : Fin X.1} (hi : ¬ P i) :
    Fam.Hom.index (restrictHom X P) i = none :=
  (exists_restrictHom X P).choose_spec.2.1 i hi

theorem slot_restrictHom (P : Fin X.1 → Prop) (i : Fin X.1)
    (h : Fam.Hom.index (restrictHom X P) i = some i) : slot (restrictHom X P) h = 𝟙 (X.2 i) :=
  (exists_restrictHom X P).choose_spec.2.2 i h

/-- The members a morphism sends to members with the property. -/
abbrev pullProp (f : X ⟶ Y) (P : Fin Y.1 → Prop) (i : Fin X.1) : Prop :=
  ∃ l, Fam.Hom.index f i = some l ∧ P l

theorem index_restrictHom_comp (f : X ⟶ Y) (P : Fin Y.1 → Prop) (i : Fin X.1) :
    Fam.Hom.index (restrictHom X (pullProp f P) ≫ f) i =
      Fam.Hom.index (f ≫ restrictHom Y P) i := by
  rw [Fam.Hom.index_comp, Fam.Hom.index_comp]
  by_cases hi : pullProp f P i
  · rw [index_restrictHom hi]
    obtain ⟨l, hl, hP⟩ := hi
    rw [hl]
    exact hl.trans (index_restrictHom hP).symm
  · rw [index_restrictHom_of_not hi]
    rcases Option.eq_none_or_eq_some (Fam.Hom.index f i) with h | ⟨l, hl⟩
    · rw [h]
      rfl
    · rw [hl]
      exact (index_restrictHom_of_not fun hP => hi ⟨l, hl, hP⟩).symm

/-- Dropping members commutes with morphisms of families. -/
theorem restrictHom_comp (f : X ⟶ Y) (P : Fin Y.1 → Prop) :
    restrictHom X (pullProp f P) ≫ f = f ≫ restrictHom Y P := by
  refine hom_ext_slots (funext (index_restrictHom_comp f P)) fun i j hF hG => ?_
  by_cases hi : pullProp f P i
  · obtain ⟨l, hl, hP⟩ := hi
    obtain rfl : l = j := Option.some_injective _ ((((Fam.Hom.index_comp f _ i).trans
      (by rw [hl]; exact index_restrictHom hP)).symm.trans hG))
    rw [slot_comp _ f (index_restrictHom ⟨l, hl, hP⟩) hl hF,
      slot_comp f _ hl (index_restrictHom hP) hG, slot_restrictHom, slot_restrictHom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · have h : Fam.Hom.index (restrictHom X (pullProp f P) ≫ f) i = none :=
      (Fam.Hom.index_comp _ f i).trans (by rw [index_restrictHom_of_not hi]; rfl)
    exact absurd (h.symm.trans hF).symm (Option.some_ne_none j)

/-- Dropping members that a morphism does not use. -/
theorem restrictHom_comp_self (g : X ⟶ Y) {P : Fin X.1 → Prop}
    (hg : ∀ i l, Fam.Hom.index g i = some l → P i) : restrictHom X P ≫ g = g := by
  have hidx : ∀ i, Fam.Hom.index (restrictHom X P ≫ g) i = Fam.Hom.index g i := fun i => by
    rw [Fam.Hom.index_comp]
    by_cases hi : P i
    · rw [index_restrictHom hi]
      rfl
    · rw [index_restrictHom_of_not hi]
      rcases Option.eq_none_or_eq_some (Fam.Hom.index g i) with h | ⟨l, hl⟩
      · exact h.symm
      · exact absurd (hg i l hl) hi
  refine hom_ext_slots (funext hidx) fun i j hF hG => ?_
  rw [slot_comp _ g (index_restrictHom (hg i j hG)) hG hF, slot_restrictHom]
  exact Category.id_comp _

theorem restrictHom_idem (X : SurfFam.{w}) (P : Fin X.1 → Prop) :
    restrictHom X P ≫ restrictHom X P = restrictHom X P :=
  restrictHom_comp_self _ fun _ l h => by_contra fun hi =>
    Option.some_ne_none l (h.symm.trans (index_restrictHom_of_not hi))

namespace DiskFunctor

/-- The comparison of a morphism with an idempotent before it, at the idempotent. -/
theorem map_mapComp_inv {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor hC P) {D D' : {D : C // P D}}
    {e : D.1 ⟶ D.1} {g : D.1 ⟶ D'.1} (he : e ≫ e = e) (hg : e ≫ g = g) (x : F.obj D) :
    (F.mapComp e g g hg).inv.app (((F.map D D).obj ⟨e⟩).obj x) =
      ((F.map D D').obj ⟨g⟩).map ((F.mapComp e e e he).inv.app x) := by
  have h := F.mapComp_assoc e e g e g g he hg hg hg x
  rw [cancel_epi] at h
  exact (congrArg Iso.inv (Iso.ext h : ((F.map D D').obj ⟨g⟩).mapIso ((F.mapComp e e e he).app x) =
    (F.mapComp e g g hg).app (((F.map D D).obj ⟨e⟩).obj x))).symm

end DiskFunctor

namespace FamPseudo

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} (hV : V.HasProjections)

section Cell

variable (D : DiskFam.{w}) (P : Fin D.1.1 → Prop)

/-- The endomorphism that drops members acts as the identity on the members it keeps. -/
def restrictCoord (i : Fin D.1.1) (hi : P i) :
    (V.diskFunctor.map D D).obj ⟨restrictHom D.1 P⟩ ⋙ Pi.eval (V.obj D).cat i ≅
      Pi.eval (V.obj D).cat i :=
  Functor.isoWhiskerLeft _ (projIso hV D i).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (V.diskFunctor.mapComp (D := D) (D' := D)
      (D'' := diskSingle (diskMember D i)) (restrictHom D.1 P) (inertHom D.1 i) (inertHom D.1 i)
      (restrictHom_comp_self _ fun l j hl => by
        rw [index_inertHom] at hl
        by_cases h : l = i
        · exact h ▸ hi
        · exact absurd ((if_neg h).symm.trans hl).symm (Option.some_ne_none j))).symm
      (V.eval (diskMember D i)) ≪≫
    projIso hV D i

open Classical in
/-- The morphism from the endomorphism that drops members to the identity, zero outside the
members it keeps. -/
def restrictCell : (V.diskFunctor.map D D).obj ⟨restrictHom D.1 P⟩ ⟶ 𝟭 (V.obj D).total where
  app x i := if hi : P i then (restrictCoord hV D P i hi).hom.app x else 0
  naturality _ _ u := funext fun i =>
    dite_natural _ (u i) _ _ fun hi => (restrictCoord hV D P i hi).hom.naturality u
where
  dite_natural {A : Type (w + 1)} [Category.{w} A] [Preadditive A] {p : Prop} [Decidable p]
      {a b c d : A} (f : a ⟶ b) (g : c ⟶ d) (φ : p → (b ⟶ d)) (ψ : p → (a ⟶ c))
      (h : ∀ hp, f ≫ φ hp = ψ hp ≫ g) :
      f ≫ (if hp : p then φ hp else 0) = (if hp : p then ψ hp else 0) ≫ g := by
    by_cases hp : p
    · rw [dif_pos hp, dif_pos hp, h]
    · rw [dif_neg hp, dif_neg hp, comp_zero, zero_comp]

theorem restrictCell_app {x : (V.obj D).total} {i : Fin D.1.1} (hi : P i) :
    (restrictCell hV D P).app x i = (restrictCoord hV D P i hi).hom.app x := by
  classical
  exact dif_pos hi

theorem isIso_restrictCell_app (x : (V.obj D).total) {i : Fin D.1.1} (hi : P i) :
    IsIso ((restrictCell hV D P).app x i) := by
  exact (restrictCell_app hV D P hi).symm ▸ ((restrictCoord hV D P i hi).app x).isIso_hom

theorem isIso_map_restrictCell (x : (V.obj D).total) {i : Fin D.1.1} (hi : P i) :
    IsIso (((V.diskFunctor.map D D).obj ⟨restrictHom D.1 P⟩).map
      ((restrictCell hV D P).app x) i) := by
  have := isIso_restrictCell_app hV D P x hi
  exact (NatIso.isIso_map_iff (restrictCoord hV D P i hi) ((restrictCell hV D P).app x)).2 this

theorem restrictCoord_app (i : Fin D.1.1) (hi : P i) (x : (V.obj D).total)
    (h : restrictHom D.1 P ≫ inertHom D.1 i = inertHom D.1 i) :
    (restrictCoord hV D P i hi).hom.app x = (projIso hV D i).inv.app _ ≫
      (V.eval (diskMember D i)).map ((V.diskFunctor.mapComp (D := D) (D' := D)
        (D'' := diskSingle (diskMember D i)) (restrictHom D.1 P) (inertHom D.1 i)
          (inertHom D.1 i) h).inv.app x) ≫ (projIso hV D i).hom.app x :=
  congrArg (_ ≫ ·) (Category.id_comp _)

/-- On the members it keeps, the morphism is the comparison of the idempotent. -/
theorem restrictCell_idem (x : (V.obj D).total) (i : Fin D.1.1) (hi : P i) :
    (restrictCell hV D P).app (((V.diskFunctor.map D D).obj ⟨restrictHom D.1 P⟩).obj x) i =
      (V.diskFunctor.mapComp (D := D) (D' := D) (D'' := D) (restrictHom D.1 P) (restrictHom D.1 P)
        (restrictHom D.1 P) (restrictHom_idem D.1 P)).inv.app x i := by
  refine (restrictCell_app hV D P hi).trans ?_
  let F := V.diskFunctor
  let e := restrictHom D.1 P
  have hπ : e ≫ inertHom D.1 i = inertHom D.1 i := restrictHom_comp_self _ fun l j hl => by
    rw [index_inertHom] at hl
    by_cases h : l = i
    · exact h ▸ hi
    · exact absurd ((if_neg h).symm.trans hl).symm (Option.some_ne_none j)
  exact (restrictCoord_app hV D P i hi _ hπ).trans
    (finish (V.eval (diskMember D i))
      ((projIso hV D i).inv.naturality
        ((F.mapComp (D := D) (D' := D) (D'' := D) e e e (restrictHom_idem D.1 P)).inv.app x))
      ((projIso hV D i).inv_hom_id_app _)
      (F.map_mapComp_inv (D := D) (D' := diskSingle (diskMember D i)) (restrictHom_idem D.1 P)
        hπ x))
where
  finish {A B : Type _} [Category A] [Category B] (ev : A ⥤ B) {b₀ b₁ : B} {p₀ p₁ : A}
      {π₀ : b₀ ⟶ ev.obj p₀} {π₁ : b₁ ⟶ ev.obj p₁} {π₁' : ev.obj p₁ ⟶ b₁} {ci : p₀ ⟶ p₁}
      {Gm : p₀ ⟶ p₁} {mi : b₀ ⟶ b₁} (hn : mi ≫ π₁ = π₀ ≫ ev.map Gm) (hπ : π₁ ≫ π₁' = 𝟙 b₁)
      (key : ci = Gm) : π₀ ≫ ev.map ci ≫ π₁' = mi := by
    subst key
    rw [← reassoc_of% hn, hπ, Category.comp_id]

/-- A morphism that only uses the members kept sends the morphism to the comparison. -/
theorem map_restrictCell {D' : DiskFam.{w}} (g : D.1 ⟶ D'.1)
    (hg : ∀ i l, Fam.Hom.index g i = some l → P i) (x : (V.obj D).total) :
    ((V.diskFunctor.map D D').obj ⟨g⟩).map ((restrictCell hV D P).app x) =
      (V.diskFunctor.mapComp (D := D) (D' := D) (D'' := D') (restrictHom D.1 P) g g
        (restrictHom_comp_self g hg)).inv.app x := by
  let F := V.diskFunctor
  let e := restrictHom D.1 P
  let ex := ((F.map D D).obj ⟨e⟩).obj x
  let G := (F.map D D').obj ⟨g⟩
  let c := F.mapComp (D := D) (D' := D) (D'' := D') e g g (restrictHom_comp_self g hg)
  let m := F.mapComp (D := D) (D' := D) (D'' := D) e e e (restrictHom_idem D.1 P)
  let κ := restrictCell hV D P
  funext j
  have hΦ : IsMultiOn (fun i => Fam.Hom.index g i = some j)
      (G ⋙ Pi.eval (fun j => (V.obj D').cat j) j) :=
    (isMultiOn_coord ((V.val D D').obj ⟨g⟩) j).congr fun i =>
      iff_of_eq (congrArg (· = some j) (congrFun (V.index_val g) i))
  have h₁ : c.inv.app ex = G.map (m.inv.app x) :=
    F.map_mapComp_inv (restrictHom_idem D.1 P) (restrictHom_comp_self g hg) x
  have h₂ : G.map (m.inv.app x) j = G.map (κ.app ex) j :=
    hΦ.map_eq _ _ fun i hi => (restrictCell_idem hV D P x i (hg i j hi)).symm
  have h₃ : G.map (((F.map D D).obj ⟨e⟩).map (κ.app x)) j ≫ c.inv.app x j =
      c.inv.app ex j ≫ G.map (κ.app x) j :=
    congrFun (c.inv.naturality (κ.app x)) j
  have hκ : κ.app ex ≫ κ.app x = ((F.map D D).obj ⟨e⟩).map (κ.app x) ≫ κ.app x :=
    (κ.naturality (κ.app x)).symm
  have : IsIso (G.map (((F.map D D).obj ⟨e⟩).map (κ.app x)) j) :=
    hΦ.isIso_map _ fun i hi => isIso_map_restrictCell hV D P x (hg i j hi)
  refine ((cancel_epi (G.map (((F.map D D).obj ⟨e⟩).map (κ.app x)) j)).1 ?_).symm
  rw [h₃, h₁, h₂]
  exact congrFun ((G.map_comp _ _).symm.trans ((congrArg G.map hκ).trans (G.map_comp _ _))) j

end Cell

variable {X : SurfFam.{w}} {E : Pr.{w, w, w + 1} k} (P : Fin X.1 → Prop)

/-- The two comparisons of a morphism and the endomorphisms that drop members agree on the
members kept. -/
theorem restrictCell_natural {D D' : DiskFam.{w}} (a : D.1 ⟶ D'.1) (P' : Fin D'.1.1 → Prop)
    (b : D.1 ⟶ D'.1) (hb : restrictHom D.1 (pullProp a P') ≫ a = b)
    (hb' : a ≫ restrictHom D'.1 P' = b) (x : (V.obj D).total) {j : Fin D'.1.1} (hj : P' j) :
    ((V.diskFunctor.mapComp (restrictHom D.1 (pullProp a P')) a b hb).hom.app x ≫
        ((V.diskFunctor.map D D').obj ⟨a⟩).map
          ((restrictCell hV D (pullProp a P')).app x)) j =
      ((V.diskFunctor.mapComp a (restrictHom D'.1 P') b hb').hom.app x ≫
        (restrictCell hV D' P').app (((V.diskFunctor.map D D').obj ⟨a⟩).obj x)) j := by
  let F := V.diskFunctor
  let S : DiskFam.{w} := diskSingle (diskMember D' j)
  let π : D'.1 ⟶ S.1 := inertHom D'.1 j
  let g : D.1 ⟶ S.1 := a ≫ π
  have hπ : ∀ l m, Fam.Hom.index π l = some m → P' l := fun l m hl => by
    by_cases h : l = j
    · exact h ▸ hj
    · have := congrFun (index_inertHom D'.1 j) l
      exact absurd ((this.trans (if_neg h)).symm.trans hl).symm (Option.some_ne_none m)
  have hg : ∀ i m, Fam.Hom.index g i = some m → pullProp a P' i := fun i m hi => by
    rw [Fam.Hom.index_comp, Option.bind_eq_some_iff] at hi
    obtain ⟨l, hl, hlm⟩ := hi
    exact ⟨l, hl, hπ l m hlm⟩
  have hbg : b ≫ π = g := by
    rw [← hb', Category.assoc, restrictHom_comp_self π hπ]
  have hbg' : restrictHom D.1 (pullProp a P') ≫ g = g := restrictHom_comp_self g hg
  let c := F.mapComp (D := D) (D' := D') (D'' := S) a π g rfl
  let cb := F.mapComp (D := D) (D' := D') (D'' := S) b π g hbg
  let Pj := (F.map D' S).obj ⟨π⟩
  have hκ := map_restrictCell hV D (pullProp a P') g hg x
  have hκ' := map_restrictCell hV D' P' π hπ (((F.map D D').obj ⟨a⟩).obj x)
  have hA := F.mapComp_assoc (restrictHom D.1 (pullProp a P')) a π b g g hb rfl hbg hbg' x
  have hA' := F.mapComp_assoc a (restrictHom D'.1 P') π b π g hb'
    (restrictHom_comp_self π hπ) hbg rfl x
  have hc := c.inv.naturality ((restrictCell hV D (pullProp a P')).app x)
  refine proj_injective hV D' j ?_
  exact compare (Pj := Pj) (c.app x) (c.app _) (cb.app x)
    ((F.mapComp (restrictHom D.1 (pullProp a P')) g g hbg').app x)
    ((F.mapComp (restrictHom D'.1 P') π π (restrictHom_comp_self π hπ)).app
      (((F.map D D').obj ⟨a⟩).obj x)) hA hA' hc hκ hκ'
where
  proj_injective (hV : V.HasProjections) (D' : DiskFam.{w}) (j : Fin D'.1.1)
      {y z : (V.obj D').total} {u v : y ⟶ z}
      (h : ((V.diskFunctor.map D' (diskSingle (diskMember D' j))).obj ⟨inertHom D'.1 j⟩).map u =
        ((V.diskFunctor.map D' (diskSingle (diskMember D' j))).obj ⟨inertHom D'.1 j⟩).map v) :
      u j = v j := by
    exact (NatIso.naturality_1 (projIso hV D' j) u).symm.trans
      ((congrArg (fun t => (projIso hV D' j).inv.app y ≫ (V.eval (diskMember D' j)).map t ≫
        (projIso hV D' j).hom.app z) h).trans (NatIso.naturality_1 (projIso hV D' j) v))
  compare {A B : Type _} [Category A] [Category B] {Pj : A ⥤ B} {bx a₁ a₂ ax : A}
      {g₀ g₁ : B} {c₁ : bx ⟶ a₁} {c₂ : bx ⟶ a₂} {k₁ : a₁ ⟶ ax} {k₂ : a₂ ⟶ ax}
      {gk : g₁ ⟶ g₀} (c : g₀ ≅ Pj.obj ax) (ce : g₁ ≅ Pj.obj a₁) (cb : g₀ ≅ Pj.obj bx)
      (cg : g₀ ≅ g₁) (cπ : Pj.obj ax ≅ Pj.obj a₂)
      (hA : cb.hom ≫ Pj.map c₁ = cg.hom ≫ ce.hom) (hA' : cb.hom ≫ Pj.map c₂ = c.hom ≫ cπ.hom)
      (hc : Pj.map k₁ ≫ c.inv = ce.inv ≫ gk) (hκ : gk = cg.inv) (hκ' : Pj.map k₂ = cπ.inv) :
      Pj.map (c₁ ≫ k₁) = Pj.map (c₂ ≫ k₂) := by
    subst hκ
    rw [← cancel_epi cb.hom, ← cancel_mono c.inv, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [hc, reassoc_of% hA, reassoc_of% hA', Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      reassoc_of% hκ', Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- An isomorphism of cocones on objects over a family from isomorphisms of the legs. -/
def sliceIso {G G' : V.diskFunctor.SliceCocone X E.carrier} (e : ∀ D f, G.leg D f ≅ G'.leg D f)
    (comm : ∀ {D D' : DiskFam.{w}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ X) (f : D.1 ⟶ X)
      (w : a ≫ f' = f), (e D f).hom ≫ (G'.cell a f' f w).hom =
        (G.cell a f' f w).hom ≫ Functor.whiskerLeft ((V.diskFunctor.map D D').obj ⟨a⟩)
          (e D' f').hom) : G ≅ G' where
  hom := ⟨fun D f => (e D f).hom, comm⟩
  inv := ⟨fun D f => (e D f).inv, fun a f' f w => by
    rw [Iso.inv_comp_eq, ← Category.assoc, comm a f' f w, Category.assoc,
      ← Functor.whiskerLeft_comp, Iso.hom_inv_id, Functor.whiskerLeft_id']
    exact (Category.comp_id _).symm⟩
  hom_inv_id := DiskFunctor.SliceCocone.hom_ext fun D f => (e D f).hom_inv_id
  inv_hom_id := DiskFunctor.SliceCocone.hom_ext fun D f => (e D f).inv_hom_id

variable (H : V.diskFunctor.PathCocone X E.carrier)
  (hH : ∀ (D : DiskFam.{w}) (f : D.1 ⟶ X), IsMultiOn (pullProp f P) (H.cocone.leg D f))

/-- The comparison of a leg with the one where members have been dropped. -/
def restrictLeg (D : DiskFam.{w}) (f : D.1 ⟶ X) :
    (H.precomp (restrictHom X P)).cocone.leg D f ≅ H.cocone.leg D f :=
  H.cocone.cell (restrictHom D.1 (pullProp f P)) f (f ≫ restrictHom X P) (restrictHom_comp f P) ≪≫
    @asIso _ _ _ _ (Functor.whiskerRight (restrictCell hV D (pullProp f P)) (H.cocone.leg D f))
      (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun x =>
        (hH D f).isIso_map _ fun _ hi => isIso_restrictCell_app hV D _ x hi) ≪≫
    Functor.leftUnitor _

/-- A cocone that only sees members with the property is its composite with the endomorphism that
drops the others. -/
def restrictIso : H.precomp (restrictHom X P) ≅ H :=
  V.pathCoconeIso (sliceIso (restrictLeg hV P H hH) fun {D D'} a f' f w => by
    subst w
    ext x
    let R := restrictHom X P
    let e := restrictHom D.1 (pullProp (a ≫ f') P)
    let e' := restrictHom D'.1 (pullProp f' P)
    let G := H.cocone
    have hp : pullProp a (pullProp f' P) = pullProp (a ≫ f') P := funext fun i => propext <| by
      simp only [pullProp, Fam.Hom.index_comp, Option.bind_eq_some_iff]
      exact ⟨fun ⟨l, hl, m, hm, h⟩ => ⟨m, ⟨l, hl, hm⟩, h⟩,
        fun ⟨m, ⟨l, hl, hm⟩, h⟩ => ⟨l, hl, m, hm, h⟩⟩
    have hb : e ≫ a = a ≫ e' := by
      have := restrictHom_comp a (pullProp f' P)
      rwa [hp] at this
    have hbf : (e ≫ a) ≫ f' = (a ≫ f') ≫ R := by rw [Category.assoc, restrictHom_comp]
    have ha' : a ≫ f' ≫ R = (a ≫ f') ≫ R := (Category.assoc _ _ _).symm
    have h₁ := G.cell_comp e a (e ≫ a) f' (a ≫ f') ((a ≫ f') ≫ R) rfl rfl
      (restrictHom_comp (a ≫ f') P) hbf x
    have h₂ := G.cell_comp a e' (e ≫ a) f' (f' ≫ R) ((a ≫ f') ≫ R) hb.symm
      (restrictHom_comp f' P) ha' hbf x
    have h₃ := (G.cell a f' (a ≫ f') rfl).hom.naturality
      ((restrictCell hV D (pullProp (a ≫ f') P)).app x)
    have h₄ : (G.leg D' f').map ((V.diskFunctor.mapComp e a (e ≫ a) rfl).hom.app x ≫
          ((V.diskFunctor.map D D').obj ⟨a⟩).map
            ((restrictCell hV D (pullProp (a ≫ f') P)).app x)) =
        (G.leg D' f').map ((V.diskFunctor.mapComp a e' (e ≫ a) hb.symm).hom.app x ≫
          (restrictCell hV D' (pullProp f' P)).app
            (((V.diskFunctor.map D D').obj ⟨a⟩).obj x)) :=
      (hH D' f').map_eq _ _ fun j hj => by
        have := restrictCell_natural hV a (pullProp f' P) (e ≫ a)
        rw [hp] at this
        exact this rfl hb.symm x hj
    exact paste (G.leg D' f') h₁ h₂ h₃ h₄)
where
  paste {A B : Type _} [Category A] [Category B] (L : A ⥤ B) {p q r r' : B} {bx aex eax ax : A}
      {c₁ : bx ⟶ aex} {c₂ : bx ⟶ eax} {k₁ : aex ⟶ ax} {k₂ : eax ⟶ ax}
      {ce : p ⟶ q} {Lk : q ⟶ r} {ca : r ⟶ L.obj ax} {ca' : p ⟶ r'} {ce' : r' ⟶ L.obj eax}
      {caq : q ⟶ L.obj aex} {cb : p ⟶ L.obj bx} (h₁ : ce ≫ caq = cb ≫ L.map c₁)
      (h₂ : ca' ≫ ce' = cb ≫ L.map c₂) (h₃ : Lk ≫ ca = caq ≫ L.map k₁)
      (h₄ : L.map (c₁ ≫ k₁) = L.map (c₂ ≫ k₂)) :
      (ce ≫ Lk ≫ 𝟙 r) ≫ ca = ca' ≫ ce' ≫ L.map k₂ ≫ 𝟙 _ := by
    rw [Category.comp_id, Category.comp_id, Category.assoc, h₃, reassoc_of% h₁,
      reassoc_of% h₂, ← L.map_comp, ← L.map_comp, h₄]

end FamPseudo

end FactorizationHomology.Bridge

end
