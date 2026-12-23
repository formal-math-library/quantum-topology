import Canon.Lemmas.ComplementaryLemmas.PowersetExtension.SupLattice
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Kan extensions of power sets

A map of complete lattices out of the power set of `X` is a family of elements indexed by `X`, and a
map into it is a family of maps to the truth values indexed by `X`. So if every element of a functor
`G : E ⥤ Type` has a first origin over a functor `K : J ⥤ E` (`HasFirstOrigins`), then the power
sets of `G` with direct images are the left Kan extension of their restriction along `K`, and those
with inverse images are the right Kan extension of theirs.
-/

universe v w u

open CategoryTheory Bicategory Pseudofunctor Pseudofunctor.StrongTrans Opposite

namespace ComplementaryLemmas.PowersetExtension

open SupLattice

/-- The power set of a set. -/
abbrev powerset (X : Type u) : SupLattice.{u} := ⟨Set X⟩

section Image

variable {X Y Z : Type u}

/-- Direct image along a map of sets. -/
def image (f : X ⟶ Y) : powerset X ⟶ powerset Y :=
  sSupHom.setImage f

/-- Inverse image along a map of sets. -/
def preimage (f : X ⟶ Y) : powerset Y ⟶ powerset X where
  toFun A := f ⁻¹' A
  map_sSup' := map_sSup (CompleteLatticeHom.setPreimage f)

/-- The values of direct image. -/
@[simp]
theorem apply_image (f : X ⟶ Y) (A : Set X) : apply (image f) A = f '' A := rfl

/-- Direct image along an identity. -/
theorem image_id (X : Type u) : image (𝟙 X) = 𝟙 (powerset X) :=
  hom_ext fun A => Set.image_id A

/-- Inverse image along an identity. -/
theorem preimage_id (X : Type u) : preimage (𝟙 X) = 𝟙 (powerset X) := rfl

/-- Direct image along a composite. -/
theorem image_comp (f : X ⟶ Y) (g : Y ⟶ Z) : image (f ≫ g) = image f ≫ image g :=
  hom_ext fun A => Set.image_comp g f A

/-- Inverse image along a composite. -/
theorem preimage_comp (f : X ⟶ Y) (g : Y ⟶ Z) : preimage (f ≫ g) = preimage g ≫ preimage f :=
  rfl

end Image

variable {J E : Type w} [Category.{v} J] [Category.{v} E] (K : J ⥤ E) (G : E ⥤ Type u)

/-- The power sets of the values of a functor to sets, with direct images. -/
def directImage : LocallyDiscrete E ⥤ᵖ SupLattice.{u} :=
  LocallyDiscrete.mkPseudofunctor (fun e => powerset (G.obj e)) (fun f => image (G.map f))
    (fun e => eqToIso ((congrArg image (G.map_id e)).trans (image_id _)))
    (fun f g => eqToIso ((congrArg image (G.map_comp f g)).trans (image_comp _ _)))
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- The power sets of the values of a functor to sets, with inverse images. -/
def inverseImage : LocallyDiscrete Eᵒᵖ ⥤ᵖ SupLattice.{u} :=
  LocallyDiscrete.mkPseudofunctor (fun e => powerset (G.obj e.unop))
    (fun f => preimage (G.map f.unop))
    (fun e => eqToIso ((congrArg preimage (G.map_id e.unop)).trans (preimage_id _)))
    (fun f g => eqToIso ((congrArg preimage (G.map_comp g.unop f.unop)).trans (preimage_comp _ _)))
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- Every element `x` of a value `G e` has a first origin over `J`: an element `y₀` of some
`G (K j₀)` that goes to `x` along a map `f₀ : K j₀ ⟶ e`, and from which every other such element
comes. -/
def HasFirstOrigins : Prop :=
  ∀ (e : E) (x : G.obj e), ∃ (j₀ : J) (y₀ : G.obj (K.obj j₀)) (f₀ : K.obj j₀ ⟶ e),
    G.map f₀ y₀ = x ∧ ∀ (j : J) (y : G.obj (K.obj j)) (f : K.obj j ⟶ e), G.map f y = x →
      ∃ u : j₀ ⟶ j, G.map (K.map u) y₀ = y ∧ K.map u ≫ f = f₀

section Ext

variable {X : Type u} {L M : SupLattice.{u}}

/-- Every set is the supremum of its points. -/
theorem sSup_singleton_image (A : Set X) : sSup ((fun x : X => ({x} : Set X)) '' A) = A := by
  rw [Set.sSup_eq_sUnion, Set.sUnion_image, Set.biUnion_of_singleton]

/-- Maps out of a lattice that is identified with a power set are determined by their values at the
points. -/
theorem hom_ext_of_points (e : L ⟶ powerset X) (he : Function.Bijective (apply e)) {f g : L ⟶ M}
    (h : ∀ l x, apply e l = {x} → apply f l = apply g l) : f = g := by
  refine hom_ext fun l => ?_
  choose p hp using fun x : X => he.2 {x}
  have hl : l = sSup (p '' apply e l) := he.1 (by
    rw [apply_sSup, ← Set.image_comp]
    refine (sSup_singleton_image (apply e l)).symm.trans ?_
    exact congrArg sSup (Set.image_congr fun x _ => (hp x).symm))
  rw [hl, apply_sSup, apply_sSup, ← Set.image_comp, ← Set.image_comp]
  exact congrArg sSup (Set.image_congr fun x _ => h _ x (hp x))

/-- The map out of a power set with given values at the points. -/
def liftPoints (v : X → M.carrier) : powerset X ⟶ M where
  toFun A := sSup (v '' A)
  map_sSup' s := by
    rw [Set.image_sSup, Set.sSup_eq_sUnion, sSup_sUnion, sSup_image, iSup_image]

/-- The values at the points of `liftPoints`. -/
@[simp]
theorem apply_liftPoints (v : X → M.carrier) (x : X) : apply (liftPoints v) {x} = v x := by
  change sSup (v '' {x}) = v x
  rw [Set.image_singleton, sSup_singleton]

end Ext

section LeftKanExtension

variable {K G}

/-- A natural family of elements over `J` extends to `E`. -/
theorem HasFirstOrigins.exists_extension (h : HasFirstOrigins K G)
    (Ψ' : LocallyDiscrete E ⥤ᵖ SupLattice.{u})
    (w : ∀ j, G.obj (K.obj j) → (Ψ'.obj ⟨K.obj j⟩).carrier)
    (hw : ∀ {i j : J} (u : i ⟶ j) (y : G.obj (K.obj i)),
      w j (G.map (K.map u) y) = apply (Ψ'.map (K.map u).toLoc) (w i y)) :
    ∃ v : ∀ e, G.obj e → (Ψ'.obj ⟨e⟩).carrier,
      (∀ {e e' : E} (f : e ⟶ e') (x : G.obj e),
        v e' (G.map f x) = apply (Ψ'.map f.toLoc) (v e x)) ∧ ∀ j y, v (K.obj j) y = w j y := by
  choose j₀ y₀ f₀ h₀ h₁ using h
  have key : ∀ {e : E} (x : G.obj e) (j : J) (y : G.obj (K.obj j)) (f : K.obj j ⟶ e),
      G.map f y = x →
        apply (Ψ'.map (f₀ e x).toLoc) (w (j₀ e x) (y₀ e x)) = apply (Ψ'.map f.toLoc) (w j y) := by
    intro e x j y f hf
    obtain ⟨u, rfl, hu⟩ := h₁ e x j y f hf
    rw [hw, ← hu]
    exact apply_map_comp Ψ' (K.map u).toLoc f.toLoc _
  refine ⟨fun e x => apply (Ψ'.map (f₀ e x).toLoc) (w (j₀ e x) (y₀ e x)), fun {e e'} f x => ?_,
    fun j y => ?_⟩
  · refine (key _ (j₀ e x) (y₀ e x) (f₀ e x ≫ f) ?_).trans
      (apply_map_comp Ψ' (f₀ e x).toLoc f.toLoc _)
    rw [G.map_comp, types_comp_apply, h₀]
  · refine (key _ j y (𝟙 _) (by rw [G.map_id]; rfl)).trans ?_
    exact apply_map_id Ψ' _ _

/-- Maps out of a power set are determined by their values at the points. -/
theorem hom_ext_points {X : Type u} {M : SupLattice.{u}} {f g : powerset X ⟶ M}
    (h : ∀ x : X, apply f {x} = apply g {x}) : f = g :=
  hom_ext_of_points (𝟙 _) Function.bijective_id fun l x hl => by
    obtain rfl : l = {x} := hl
    exact h x

/-- A natural transformation out of the power sets with direct images, from its values at the
points. -/
def transOfPoints {Ψ' : LocallyDiscrete E ⥤ᵖ SupLattice.{u}}
    (v : ∀ e, G.obj e → (Ψ'.obj ⟨e⟩).carrier)
    (hv : ∀ {e e' : E} (f : e ⟶ e') (x : G.obj e),
      v e' (G.map f x) = apply (Ψ'.map f.toLoc) (v e x)) : directImage G ⟶ Ψ' :=
  transMk (fun e => liftPoints (v e.as)) fun {e e'} f A => by
    have key : image (G.map f.as) ≫ liftPoints (v e'.as) = liftPoints (v e.as) ≫ Ψ'.map f :=
      hom_ext_points fun x => by
        rw [apply_comp, apply_comp, apply_liftPoints, apply_image, Set.image_singleton,
          apply_liftPoints]
        exact hv f.as x
    exact congrArg (fun g => apply g A) key

/-- The power sets with direct images on `E` are the left Kan extension of their restriction to `J`,
when every element has a first origin over `J`. -/
theorem HasFirstOrigins.isLeftKanExtension (h : HasFirstOrigins K G)
    {Φ : LocallyDiscrete J ⥤ᵖ SupLattice.{u}} (η : Φ ⟶ K.toPseudofunctor.comp (directImage G))
    (hη : ∀ j, Function.Bijective (apply (η.app j))) : IsLeftKanExtension η := by
  choose p hp using fun (j : J) (y : G.obj (K.obj j)) =>
    (hη ⟨j⟩).2 ({y} : Set (G.obj (K.obj j)))
  refine isLeftKanExtension_of_apply η (fun Ψ' α β hαβ e x => ?_) fun Ψ' η' => ?_
  · refine congrArg (fun g => apply g x) (hom_ext_points (f := α.app e) (g := β.app e) fun x => ?_)
    obtain ⟨j, y, f, rfl, -⟩ := h e.as x
    have hf : ({G.map f y} : Set (G.obj e.as)) = G.map f '' {y} := Set.image_singleton.symm
    have hy := (congrArg (apply (α.app ⟨K.obj j⟩)) (hp j y)).symm.trans
      ((hαβ ⟨j⟩ (p j y)).trans (congrArg (apply (β.app ⟨K.obj j⟩)) (hp j y)))
    exact (congrArg (apply (α.app e)) hf).trans
      ((apply_naturality α f.toLoc ({y} : Set (G.obj (K.obj j)))).trans
        ((congrArg (apply (Ψ'.map f.toLoc)) hy).trans
          ((apply_naturality β f.toLoc ({y} : Set (G.obj (K.obj j)))).symm.trans
            (congrArg (apply (β.app e)) hf.symm))))
  · have hpu {i j : J} (u : i ⟶ j) (y : G.obj (K.obj i)) :
        p j (G.map (K.map u) y) = apply (Φ.map u.toLoc) (p i y) := by
      apply (hη ⟨j⟩).1
      rw [hp, apply_naturality, hp]
      exact Set.image_singleton.symm
    obtain ⟨v, hv, hw⟩ := h.exists_extension Ψ' (fun j y => apply (η'.app ⟨j⟩) (p j y))
      fun {i j} u y => by
        rw [hpu]
        exact apply_naturality η' u.toLoc (p i y)
    refine ⟨transOfPoints v hv, fun j l => ?_⟩
    have key : η.app j ≫ (transOfPoints v hv).app (K.toPseudofunctor.obj j) = η'.app j :=
      hom_ext_of_points (η.app j) (hη j) fun l x hl => by
        obtain rfl : l = p j.as x := (hη j).1 (hl.trans (hp j.as x).symm)
        exact (congrArg (apply ((transOfPoints v hv).app ⟨K.obj j.as⟩)) hl).trans
          ((apply_liftPoints (v (K.obj j.as)) x).trans (hw j.as x))
    exact congrArg (fun g => apply g l) key

end LeftKanExtension

section RightKanExtension

/-- The map into a power set that sends `l` to the set of the `x` with `y x ∈ v x l`. -/
def liftMem {X : Type u} {L : SupLattice.{u}} {Y : X → Type u} (v : ∀ x, L ⟶ powerset (Y x))
    (y : ∀ x, Y x) : L ⟶ powerset X where
  toFun l := {x | y x ∈ apply (v x) l}
  map_sSup' s := by
    ext x
    have hx := apply_sSup (v x) s
    change y x ∈ apply (v x) (sSup s) ↔ _
    rw [hx]
    simp

/-- A map of complete lattices that is a bijection has an inverse. -/
theorem exists_inverse {L M : SupLattice.{u}} (e : L ⟶ M) (he : Function.Bijective (apply e)) :
    ∃ g : M ⟶ L, ∀ y, apply e (apply g y) = y := by
  choose g hg using he.2
  refine ⟨⟨g, fun s => he.1 ?_⟩, hg⟩
  rw [hg, apply_sSup, ← Set.image_comp]
  exact congrArg sSup ((Set.image_congr fun y _ => hg y).trans (Set.image_id' s)).symm

variable {K G}

/-- The power sets with inverse images on `E` are the right Kan extension of their restriction to
`J`, when every element has a first origin over `J`. -/
theorem HasFirstOrigins.isRightKanExtension (h : HasFirstOrigins K G)
    {Φ : LocallyDiscrete Jᵒᵖ ⥤ᵖ SupLattice.{u}}
    (ε : K.op.toPseudofunctor.comp (inverseImage G) ⟶ Φ)
    (hε : ∀ j, Function.Bijective (apply (ε.app j))) : IsRightKanExtension ε := by
  refine isRightKanExtension_of_apply ε (fun Ψ' α β hαβ e l => Set.ext fun x => ?_)
    fun Ψ' ε' => ?_
  · obtain ⟨j, y, f, rfl, -⟩ := h e.as.unop x
    have hy : (G.map f ⁻¹' apply (α.app e) l : Set (G.obj (K.obj j))) =
        G.map f ⁻¹' apply (β.app e) l :=
      (apply_naturality α f.op.toLoc l).symm.trans
        (((hε ⟨op j⟩).1 (hαβ ⟨op j⟩ (apply (Ψ'.map f.op.toLoc) l))).trans
          (apply_naturality β f.op.toLoc l))
    exact Set.ext_iff.1 hy y
  · choose g hg using fun j : J => exists_inverse (ε.app ⟨op j⟩) (hε ⟨op j⟩)
    let θ (j : J) : Ψ'.obj ⟨op (K.obj j)⟩ ⟶ powerset (G.obj (K.obj j)) := ε'.app ⟨op j⟩ ≫ g j
    have hθ {i j : J} (u : i ⟶ j) (l : (Ψ'.obj ⟨op (K.obj j)⟩).carrier) :
        apply (θ i) (apply (Ψ'.map (K.map u).op.toLoc) l) =
          (G.map (K.map u) ⁻¹' apply (θ j) l : Set (G.obj (K.obj i))) :=
      (hε ⟨op i⟩).1 ((hg i _).trans ((apply_naturality ε' u.op.toLoc l).trans
        ((congrArg (apply (Φ.map u.op.toLoc)) (hg j _).symm).trans
          (apply_naturality ε u.op.toLoc (apply (θ j) l)).symm)))
    choose j₀ y₀ f₀ h₀ h₁ using h
    have key {e : E} (x : G.obj e) (l : (Ψ'.obj ⟨op e⟩).carrier) (j : J) (y : G.obj (K.obj j))
        (f : K.obj j ⟶ e) (hf : G.map f y = x) :
        y₀ e x ∈ (apply (θ (j₀ e x)) (apply (Ψ'.map (f₀ e x).op.toLoc) l) : Set _) ↔
          y ∈ (apply (θ j) (apply (Ψ'.map f.op.toLoc) l) : Set _) := by
      obtain ⟨u, rfl, hu⟩ := h₁ e x j y f hf
      have hl : apply (Ψ'.map (f₀ e x).op.toLoc) l =
          apply (Ψ'.map (K.map u).op.toLoc) (apply (Ψ'.map f.op.toLoc) l) := by
        rw [← hu]
        exact apply_map_comp Ψ' f.op.toLoc (K.map u).op.toLoc l
      exact Set.ext_iff.1 ((congrArg (apply (θ _)) hl).trans (hθ u _)) (y₀ e x)
    refine ⟨transMk (fun e => liftMem (fun x => Ψ'.map (f₀ e.as.unop x).op.toLoc ≫ θ _)
      (y₀ e.as.unop)) fun {e e'} f l => Set.ext fun x => ?_, fun j l => ?_⟩
    · refine Iff.trans ?_ (key (G.map f.as.unop x) l _ (y₀ e'.as.unop x)
        (f₀ e'.as.unop x ≫ f.as.unop) ?_).symm
      · exact Iff.of_eq (congrArg (fun A : Set _ => y₀ e'.as.unop x ∈ A)
          (congrArg (apply (θ _)) (apply_map_comp Ψ' f (f₀ e'.as.unop x).op.toLoc l).symm))
      · rw [G.map_comp, types_comp_apply, h₀]
    · refine Eq.trans (congrArg (apply (ε.app j)) (Set.ext fun x : G.obj (K.obj j.as.unop) => ?_))
        (hg j.as.unop _)
      refine (key x l j.as.unop x (𝟙 _) (by rw [G.map_id]; rfl)).trans ?_
      exact Iff.of_eq (congrArg (fun A : Set _ => x ∈ A)
        (congrArg (apply (θ _)) (apply_map_id Ψ' _ l)))

end RightKanExtension

section Cocone

/-- A cocone of sets in which the elements over each element of the vertex have a first one, with
unique maps from it to the others: every element has a first origin in the diagram. -/
theorem hasFirstOrigins_incl (G : WithTerminal J ⥤ Type u)
    (h : ∀ z : G.obj WithTerminal.star, ∃ (j₀ : J) (y₀ : G.obj (WithTerminal.incl.obj j₀)),
      G.map (WithTerminal.starTerminal.from _) y₀ = z ∧
        ∀ (j : J) (y : G.obj (WithTerminal.incl.obj j)),
          G.map (WithTerminal.starTerminal.from _) y = z →
            ∃! u : j₀ ⟶ j, G.map (WithTerminal.incl.map u) y₀ = y) :
    HasFirstOrigins WithTerminal.incl G := fun e x => by
  obtain ⟨j₀, y₀, hz, hu⟩ := h (G.map (WithTerminal.starTerminal.from e) x)
  have hstar {i j : WithTerminal J} (f : i ⟶ j) (y : G.obj i) :
      G.map (WithTerminal.starTerminal.from j) (G.map f y) =
        G.map (WithTerminal.starTerminal.from i) y := by
    rw [← types_comp_apply (G.map f), ← G.map_comp]
    exact congrArg (fun t => G.map t y) (WithTerminal.starTerminal.hom_ext _ _)
  match e with
  | .of j' =>
    obtain ⟨u, hu₁, hu₂⟩ := hu j' x rfl
    refine ⟨j₀, y₀, WithTerminal.incl.map u, hu₁, fun j y f hf => ?_⟩
    obtain ⟨f', rfl⟩ := WithTerminal.incl.map_surjective f
    obtain ⟨u', hu', -⟩ := hu j y (by rw [← hf]; exact (hstar _ y).symm)
    refine ⟨u', hu', ?_⟩
    rw [← hu₂ (u' ≫ f') (by
      beta_reduce
      rw [Functor.map_comp, G.map_comp, types_comp_apply, hu']
      exact hf), Functor.map_comp]
    rfl
  | .star =>
    refine ⟨j₀, y₀, WithTerminal.starTerminal.from _, hz.trans (ConcreteCategory.congr_hom
      ((congrArg G.map (WithTerminal.starTerminal.hom_ext _ (𝟙 _))).trans (G.map_id _)) x),
      fun j y f hf => ?_⟩
    obtain ⟨u, hu', -⟩ := hu j y (by rw [← hf]; exact (hstar _ y).symm)
    exact ⟨u, hu', WithTerminal.starTerminal.hom_ext _ _⟩

end Cocone

end ComplementaryLemmas.PowersetExtension
