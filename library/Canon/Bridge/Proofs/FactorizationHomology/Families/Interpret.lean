/-
Cocones on the unions of smooth discs of a family, as functors on tuples.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Member
import Canon.Bridge.Proofs.FactorizationHomology.Families.Squares
import Mathlib.CategoryTheory.Localization.Pi

/-!
# Cocones on a family as functors on tuples

For a family of small surfaces, a cocone on the families of unions of smooth discs of the members
is a functor on the tuples of objects of their values, which inverts the tuples of arrows with
invertible vertical parts.

* `famReps X`: the representatives of the families over the family.
* `FamPseudo.interpret`: the functor of a cocone on them.
* `FamPseudo.interpretMap`, `FamPseudo.cocone_map_of_interpret`: transformations of these
  functors and maps of cocones.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open OperadicNerve Surface

namespace FamPseudo

variable {X : SurfFam.{w}} [∀ l, Small.{w} (X.2 l)]

theorem isMinimal_discReps : IsMinimal (X := X) fun l => discReps (X.2 l) := by
  intro l K e j q hq
  obtain ⟨p, -, hp⟩ := DiskFunctor.Representatives.exists_hom_of_iso _
    (SmoothDiscs.exists_iso_ofHom (smallCopy (X.2 l)) K.2 e).choose_spec
    (Category.id_comp ((discReps (X.2 l)).incl j)) hq
  exact ⟨p, hp⟩

variable (X)

/-- The families of unions of smooth discs of the members represent the families over the
family. -/
abbrev famReps :=
  familyRepresentatives (X := X) (fun l => discReps (X.2 l)) isMinimal_discReps

variable {k : Type w} [CommRing k] (V : DiskPseudo.{w} k)

/-- The tuples of objects of the values at the unions of smooth discs of the members. -/
abbrev FamFibres : Type (w + 1) :=
  ∀ l, Fibres (discDiagram V (X.2 l))

variable {X} {V}

/-- The indices of a tuple. -/
abbrev tupleBase (φ : FamFibres X V) : ∀ l, SmoothDiscs (smallCopy (X.2 l)) :=
  fun l => (φ l).base

/-- The morphism of families of an arrow of tuples. -/
abbrev tupleHom {φ φ' : FamFibres X V} (b : φ ⟶ φ') :
    ((famReps X).obj (tupleBase φ)).1 ⟶ ((famReps X).obj (tupleBase φ')).1 :=
  memberwise fun l => discHom (leOfHom (b l).base)

theorem tupleHom_incl {φ φ' : FamFibres X V} (b : φ ⟶ φ') :
    tupleHom b ≫ (famReps X).incl (tupleBase φ') = (famReps X).incl (tupleBase φ) :=
  (memberwise_comp _ _).trans
    (congrArg memberwise (funext fun l => discHom_incl (leOfHom (b l).base)))

theorem discHom_comp (l : Fin X.1) {U₀ U₁ U₂ : SmoothDiscs (smallCopy (X.2 l))} (h : U₀ ≤ U₁)
    (h' : U₁ ≤ U₂) : discHom h ≫ discHom h' = discHom (h.trans h') :=
  DiskFunctor.LinearStructure.arrow_comp (discReps (X.2 l))
    (smoothDiscs_le_iff (smallCopy (X.2 l))) h h'

theorem tupleHom_comp {φ φ' φ'' : FamFibres X V} (b : φ ⟶ φ') (c : φ' ⟶ φ'') :
    tupleHom b ≫ tupleHom c = tupleHom (b ≫ c) :=
  (memberwise_comp _ _).trans (congrArg memberwise (funext fun l => discHom_comp l _ _))

variable (hV : V.HasProjections)

/-- The vertical part of an arrow of tuples. -/
def tupleStep {φ φ' : FamFibres X V} (b : φ ⟶ φ') :
    ((V.diskFunctor.map ((famReps X).obj (tupleBase φ))
      ((famReps X).obj (tupleBase φ'))).obj ⟨tupleHom b⟩).obj (fun l => (φ l).fiber) ⟶
      fun l => (φ' l).fiber :=
  fun l => (coordIso hV (fun l => ((discReps (X.2 l)).obj (φ l).base).2)
    (fun l => ((discReps (X.2 l)).obj (φ' l).base).2)
    (fun l => discHom (leOfHom (b l).base)) l fun l => (φ l).fiber).hom ≫ (b l).fiber

variable {E : Type (w + 1)} [Category.{w} E] (ψ : (famReps X).Cocone V.diskFunctor E)

/-- The image of an arrow of tuples. -/
def interpretHom {φ φ' : FamFibres X V} (b : φ ⟶ φ') :
    (ψ.app (tupleBase φ)).obj (fun l => (φ l).fiber) ⟶
      (ψ.app (tupleBase φ')).obj (fun l => (φ' l).fiber) :=
  (ψ.iso (tupleHom b) (tupleHom_incl b)).hom.app (fun l => (φ l).fiber) ≫
    (ψ.app (tupleBase φ')).map (tupleStep hV b)

theorem interpretHom_comp {φ φ' φ'' : FamFibres X V} (b : φ ⟶ φ') (c : φ' ⟶ φ'') :
    interpretHom hV ψ (b ≫ c) = interpretHom hV ψ b ≫ interpretHom hV ψ c := by
  let hA (φ : FamFibres X V) :
      ∀ l : Fin X.1, (((discReps (X.2 l)).obj (φ l).base).1).IsDiskUnion false :=
    fun l => ((discReps (X.2 l)).obj (φ l).base).2
  let x : (V.obj ((famReps X).obj (tupleBase φ))).total := fun l => (φ l).fiber
  have hstep : (V.diskFunctor.mapComp (tupleHom b) (tupleHom c) (tupleHom (b ≫ c))
        (tupleHom_comp b c)).hom.app x ≫
      ((V.diskFunctor.map _ ((famReps X).obj (tupleBase φ''))).obj ⟨tupleHom c⟩).map
        (tupleStep hV b) ≫ tupleStep hV c = tupleStep hV (b ≫ c) := by
    refine funext fun (l : Fin X.1) => ?_
    have hn := coordIso_natural hV (hA φ') (hA φ'') (fun l => discHom (leOfHom (c l).base)) l
      (tupleStep hV b)
    have hc := coordIso_comp hV (hA φ) (hA φ') (hA φ'') (fun l => discHom (leOfHom (b l).base)) l
      (fun l => discHom (leOfHom (c l).base)) (fun l => discHom (leOfHom ((b ≫ c) l).base))
      (fun l => discHom_comp l _ _) (tupleHom_comp b c) x
    exact step_paste ((V.surfaceMap ⟨_, hA φ' l⟩ ⟨_, hA φ'' l⟩).obj
      ⟨discHom (leOfHom (c l).base)⟩) hn hc (fibres_comp_fiber _ (b l) (c l))
  have hn := (ψ.iso (tupleHom c) (tupleHom_incl c)).hom.naturality (tupleStep hV b)
  have hi := ψ.iso_comp (tupleHom b) (tupleHom c) (tupleHom (b ≫ c)) (tupleHom_comp b c)
    (tupleHom_incl b) (tupleHom_incl c) (tupleHom_incl (b ≫ c)) x
  exact hom_paste (ψ.app (tupleBase φ'')) hn hi hstep
where
  step_paste {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (P : A ⥤ B) {m₀ m₁ m₂ z : B}
      {a₁ a₂ y : A} {mc : m₀ ⟶ m₁} {mu : m₁ ⟶ m₂} {cy : m₂ ⟶ P.obj y} {cb : m₁ ⟶ P.obj a₁}
      {k₁ : a₁ ⟶ a₂} {f₁ : a₂ ⟶ y} {f₂ : P.obj y ⟶ z} {q : B} {ch₀ : m₀ ⟶ q}
      {sc : q ⟶ P.obj a₂} {fbc : q ⟶ z}
      (hn : mu ≫ cy = cb ≫ P.map (k₁ ≫ f₁)) (hc : mc ≫ cb ≫ P.map k₁ = ch₀ ≫ sc)
      (hf : fbc = sc ≫ P.map f₁ ≫ f₂) :
      mc ≫ mu ≫ cy ≫ f₂ = ch₀ ≫ fbc := by
    rw [reassoc_of% hn, hf, P.map_comp, Category.assoc, reassoc_of% hc]
  hom_paste {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (P : A ⥤ B) {p₀ p₁ p₂ : B}
      {a₀ a₁ a₂ a₃ : A} {i₁ : p₀ ⟶ p₁} {s₁ : p₁ ⟶ p₂} {i₂ : p₂ ⟶ P.obj a₂} {j : p₁ ⟶ P.obj a₁}
      {k : a₁ ⟶ a₂} {s₂ : a₂ ⟶ a₃} {i : p₀ ⟶ P.obj a₀} {c : a₀ ⟶ a₁} {s : a₀ ⟶ a₃}
      (hn : s₁ ≫ i₂ = j ≫ P.map k) (hi : i₁ ≫ j = i ≫ P.map c) (hs : c ≫ k ≫ s₂ = s) :
      i ≫ P.map s = (i₁ ≫ s₁) ≫ i₂ ≫ P.map s₂ := by
    rw [Category.assoc, reassoc_of% hn, reassoc_of% hi, ← hs, P.map_comp, P.map_comp]

theorem isIso_interpretHom {φ φ' : FamFibres X V} (b : φ ⟶ φ') (hb : ∀ l, IsIso (b l).fiber) :
    IsIso (interpretHom hV ψ b) := by
  have : ∀ l : Fin X.1, IsIso (tupleStep hV b l) := fun l =>
    IsIso.comp_isIso' (Iso.isIso_hom _) (hb l)
  have : IsIso (tupleStep hV b) := (isIso_pi_iff _).2 this
  exact IsIso.comp_isIso' (inferInstance : IsIso ((ψ.iso (tupleHom b) (tupleHom_incl b)).hom.app _))
    (@Functor.map_isIso _ _ _ _ _ _ (ψ.app (tupleBase φ')) (tupleStep hV b) this)

/-- The functor on tuples of a cocone on the families of unions of smooth discs. -/
def interpret : FamFibres X V ⥤ E where
  obj φ := (ψ.app (tupleBase φ)).obj fun l => (φ l).fiber
  map b := interpretHom hV ψ b
  map_id φ := by
    have := isIso_interpretHom hV ψ (𝟙 φ) fun l => by
      rw [show (𝟙 φ : φ ⟶ φ) l = 𝟙 (φ l) from rfl, fibres_id_fiber]
      exact ((pushId _ (φ l).base).app (φ l).fiber).isIso_hom
    rw [← cancel_epi (interpretHom hV ψ (𝟙 φ)), Category.comp_id, ← interpretHom_comp,
      Category.id_comp]
  map_comp b c := interpretHom_comp hV ψ b c

/-- The arrows of tuples with invertible vertical parts. -/
abbrev famInverted : MorphismProperty (FamFibres X V) :=
  MorphismProperty.pi fun l => invertedArrows (discDiagram V (X.2 l))

theorem isInvertedBy_interpret : (famInverted (X := X) (V := V)).IsInvertedBy (interpret hV ψ) :=
  fun _ _ b hb => isIso_interpretHom hV ψ b hb

/-- The tuple of objects over given unions of smooth discs. -/
abbrev tuple (U : ∀ l, SmoothDiscs (smallCopy (X.2 l)))
    (x : (V.obj ((famReps X).obj U)).total) : FamFibres X V :=
  fun l => point (U l) (x l)

/-- A map between tuples over the same unions of smooth discs. -/
abbrev tupleVert (U : ∀ l, SmoothDiscs (smallCopy (X.2 l)))
    {x y : (V.obj ((famReps X).obj U)).total} (u : x ⟶ y) : tuple U x ⟶ tuple U y :=
  fun l => vert (u l)

theorem interpret_map_vert (U : ∀ l, SmoothDiscs (smallCopy (X.2 l)))
    {x y : (V.obj ((famReps X).obj U)).total} (u : x ⟶ y) :
    (interpret hV ψ).map (tupleVert U u) = (ψ.app U).map u := by
  let b := tupleVert U u
  let e : tuple U x ⟶ tuple U x := fun l => vert (F := discDiagram V (X.2 l)) (𝟙 (x l))
  have he : e = 𝟙 (tuple U x) := funext fun l =>
    vert_id (F := discDiagram V (X.2 l)) (j := U l) (x l)
  have h₁ : interpretHom hV ψ e = 𝟙 _ := (congrArg (interpret hV ψ).map he).trans
    ((interpret hV ψ).map_id _)
  have h₂ : tupleStep hV b = tupleStep hV e ≫ u := funext fun l => by
    change _ ≫ _ ≫ u l = (_ ≫ _ ≫ 𝟙 (x l)) ≫ u l
    exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp (u l))))).symm
  exact vert_paste (ψ.app U) h₁ h₂
where
  vert_paste {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (P : A ⥤ B) {a x y : A}
      {u : x ⟶ y} {i : P.obj x ⟶ P.obj a} {se : a ⟶ x} {sb : a ⟶ y} (h₁ : i ≫ P.map se = 𝟙 _)
      (h₂ : sb = se ≫ u) : i ≫ P.map sb = P.map u := by
    rw [h₂, P.map_comp, reassoc_of% h₁]

/-- An inclusion of unions of smooth discs, as an arrow of tuples with trivial vertical part. -/
theorem exists_tupleArrow {U U' : ∀ l, SmoothDiscs (smallCopy (X.2 l))}
    (a : ((famReps X).obj U).1 ⟶ ((famReps X).obj U').1)
    (w : a ≫ (famReps X).incl U' = (famReps X).incl U)
    (x : (V.obj ((famReps X).obj U)).total) :
    ∃ b : tuple U x ⟶ tuple U' (((V.diskFunctor.map _ _).obj ⟨a⟩).obj x),
      ∀ ψ : (famReps X).Cocone V.diskFunctor E,
        (interpret hV ψ).map b = (ψ.iso a w).hom.app x := by
  have hidx : Fam.Hom.index a = some := funext fun l =>
    (index_comp_memberwise a (fun l => (discReps (X.2 l)).incl (U' l)) l).symm.trans
      ((congrArg (fun f => Fam.Hom.index f l) w).trans
        (congrFun (index_memberwise fun l => (discReps (X.2 l)).incl (U l)) l))
  obtain ⟨q, rfl⟩ : ∃ q, a = memberwise q := ⟨_, eq_memberwise a hidx⟩
  have hq : ∀ l, q l ≫ (discReps (X.2 l)).incl (U' l) = (discReps (X.2 l)).incl (U l) := fun l => by
    have hq' := (memberwise_comp q _).symm.trans w
    let g := fun i => q i ≫ (discReps (X.2 i)).incl (U' i)
    let g' := fun i => (discReps (X.2 i)).incl (U i)
    exact (slot_memberwise g l (congrFun (index_memberwise g) l)).symm.trans
      ((slot_congr hq' _ (congrFun (index_memberwise g') l)).trans (slot_memberwise g' l _))
  have hle : ∀ l, U l ≤ U' l := fun l => SmoothDiscs.le_of_comp _ (q l) (hq l)
  obtain rfl : q = fun l => discHom (hle l) := funext fun l =>
    DiskFunctor.LinearStructure.eq_arrow (discReps (X.2 l))
      (smoothDiscs_le_iff (smallCopy (X.2 l))) (q l) (hq l)
  refine ⟨fun l => arrow (homOfLE (hle l)) (coordIso hV (fun l => ((discReps (X.2 l)).obj (U l)).2)
    (fun l => ((discReps (X.2 l)).obj (U' l)).2) (fun l => discHom (hle l)) l x).inv, ?_⟩
  exact fun ψ => arrow_paste (ψ.app U') (funext fun l => (coordIso hV _ _ _ l x).hom_inv_id)
where
  arrow_paste {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (P : A ⥤ B) {a : A} {p : B}
      {i : p ⟶ P.obj a} {s : a ⟶ a} (h : s = 𝟙 a) : i ≫ P.map s = i := by
    rw [h, P.map_id, Category.comp_id]

variable {ψ} {ψ' : (famReps X).Cocone V.diskFunctor E}

/-- A map of cocones gives a transformation of the functors on tuples. -/
def interpretMap (m : ψ ⟶ ψ') : interpret hV ψ ⟶ interpret hV ψ' where
  app φ := (m.app (tupleBase φ)).app fun l => (φ l).fiber
  naturality {φ φ'} b :=
    map_paste ((m.app (tupleBase φ')).naturality (tupleStep hV b))
      (NatTrans.congr_app (m.comm (tupleHom b) (tupleHom_incl b)) _)
where
  map_paste {A : Type (w + 1)} [Category.{w} A] {p₀ p₁ p₂ q₀ q₁ q₂ : A} {i : p₀ ⟶ p₁}
      {P : p₁ ⟶ p₂} {i' : q₀ ⟶ q₁} {P' : q₁ ⟶ q₂} {m₀ : p₀ ⟶ q₀} {m₁ : p₁ ⟶ q₁}
      {m₂ : p₂ ⟶ q₂} (h₁ : P ≫ m₂ = m₁ ≫ P') (h₂ : m₀ ≫ i' = i ≫ m₁) :
      (i ≫ P) ≫ m₂ = m₀ ≫ i' ≫ P' := by
    rw [Category.assoc, h₁, reassoc_of% h₂]

/-- A transformation of the functors on tuples comes from a map of cocones. -/
theorem cocone_map_of_interpret (θ : interpret hV ψ ⟶ interpret hV ψ') :
    ∃ m : ψ ⟶ ψ', interpretMap hV m = θ := by
  refine ⟨⟨fun U => { app := fun x => θ.app (tuple U x), naturality := fun x y u => ?_ },
    fun {U U'} a w => NatTrans.ext (funext fun x => ?_)⟩, NatTrans.ext (funext fun φ => rfl)⟩
  · have h := θ.naturality (tupleVert U u)
    exact ((congrArg (· ≫ _) (interpret_map_vert hV ψ U u)).symm.trans h).trans
      (congrArg (_ ≫ ·) (interpret_map_vert hV ψ' U u))
  · obtain ⟨b, hb⟩ := exists_tupleArrow hV (E := E) a w x
    have h := θ.naturality b
    rw [hb ψ, hb ψ'] at h
    exact h.symm

end FamPseudo

end FactorizationHomology.Bridge

end
