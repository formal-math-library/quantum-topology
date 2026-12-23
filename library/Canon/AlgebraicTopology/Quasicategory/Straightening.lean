import Canon.AlgebraicTopology.Quasicategory.Seq
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Homotopy.Equiv

/-!
# Point-set spectra and cospans of finite spaces

The file collects two point-set constructions.

* Sequential prespectra, their strict maps, and the functor that sends a space `X` to the
  prespectrum with spaces `S^n ∧ X_+`. These form a 1-category; no weak equivalence is inverted.
* Spaces homotopy equivalent to a finite simplicial set, cospans between them, the composition of
  cospans by a double mapping cylinder and their disjoint union.

The over- and the under-category of a functor are `SSet.overCategory` and `SSet.underCategory`, in
`Canon.CategoryTheory.InfinityOne.Cat`.

## Main definitions

* `Prespectrum`, `Prespectrum.Hom`, `Prespectrum.suspensionSpectrumFunctor`
* `BordSpaces`, `BordSpaces.Cospan.comp`, `BordSpaces.Cospan.tensor`
-/

universe u

open CategoryTheory unitInterval

/-- A spectrum in the point-set sense of Freed–Hopkins, also called a sequential prespectrum:
pointed spaces `E_n`, one for each natural number `n`, with structure maps
`S¹ ∧ E_n → E_{n+1}`.

See more: gaitsgory-rozenblyum-vol1 p.96
See more: freed-hopkins-reflection-positivity-invertible-phases p.39
Convention: the objects of Sptr are presented by the point-set model of sequential prespectra, with no Ω-condition; the ∞-category itself, with weak equivalences inverted, is not built here. The structure map is given on `I × E_n`, sending `{0, 1} × E_n` and `I × {base}` to the base point. -/
structure Prespectrum where
  /-- The spaces `E_n`. -/
  space : ℕ → Type u
  /-- The topology of `E_n`. -/
  [top : ∀ n, TopologicalSpace (space n)]
  /-- The base point of `E_n`. -/
  base : ∀ n, space n
  /-- The structure map `S¹ ∧ E_n → E_{n+1}`, on `I × E_n`. -/
  structMap : ∀ n, C(I × space n, space (n + 1))
  /-- The end `0` of the interval goes to the base point. -/
  structMap_zero : ∀ n e, structMap n (0, e) = base (n + 1)
  /-- The end `1` of the interval goes to the base point. -/
  structMap_one : ∀ n e, structMap n (1, e) = base (n + 1)
  /-- The base point of `E_n` goes to the base point. -/
  structMap_base : ∀ n s, structMap n (s, base n) = base (n + 1)

attribute [instance] Prespectrum.top

namespace Prespectrum

/-- A map of point-set spectra: pointed continuous maps `E_n → F_n` commuting with the structure
maps.

See more: gaitsgory-rozenblyum-vol1 p.96
See more: freed-hopkins-reflection-positivity-invertible-phases p.39
Convention: morphisms are the strict maps of the point-set model of Sptr, one continuous pointed map in each level; they are not the mapping spaces of the ∞-category Sptr. -/
@[ext]
structure Hom (E F : Prespectrum.{u}) where
  /-- The maps `E_n → F_n`. -/
  app : ∀ n, C(E.space n, F.space n)
  /-- The maps preserve base points. -/
  app_base : ∀ n, app n (E.base n) = F.base n
  /-- The maps commute with the structure maps. -/
  app_structMap : ∀ n s e, app (n + 1) (E.structMap n (s, e)) = F.structMap n (s, app n e)

instance : Category Prespectrum.{u} where
  Hom := Hom
  id _ := ⟨fun _ => ContinuousMap.id _, fun _ => rfl, fun _ _ _ => rfl⟩
  comp f g := ⟨fun n => (g.app n).comp (f.app n),
    fun n => (congrArg (g.app n) (f.app_base n)).trans (g.app_base n),
    fun n s e => (congrArg (g.app (n + 1)) (f.app_structMap n s e)).trans
      (g.app_structMap n s (f.app n e))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable (X : Type u) [TopologicalSpace X]

/-- The points of `I^n × X_+` that are collapsed in `S^n ∧ X_+`: those over the boundary of the
cube and those over the added base point. -/
def IsCollapsed {n : ℕ} (p : (Fin n → I) × (X ⊕ PUnit.{u + 1})) : Prop :=
  p.1 ∈ Cube.boundary (Fin n) ∨ p.2.isRight

/-- The space `S^n ∧ X_+`: the quotient of `I^n × X_+` collapsing those points to one. -/
abbrev suspensionSpace (n : ℕ) : Type u :=
  Quot fun p q : (Fin n → I) × (X ⊕ PUnit.{u + 1}) => IsCollapsed X p ∧ IsCollapsed X q

/-- The prespectrum with spaces `S^n ∧ X_+`; the structure maps put the suspension coordinate
first. -/
def suspensionSpectrum : Prespectrum.{u} where
  space := suspensionSpace X
  base _ := Quot.mk _ (0, .inr PUnit.unit)
  structMap n := ⟨fun p => Quot.lift
      (fun q => Quot.mk _ ((Fin.cons p.1 q.1 : Fin (n + 1) → I), q.2))
      (fun q q' h =>
        have key (r : (Fin n → I) × (X ⊕ PUnit.{u + 1})) (hr : IsCollapsed X r) :
            IsCollapsed X ((Fin.cons p.1 r.1 : Fin (n + 1) → I), r.2) :=
          hr.imp (fun ⟨i, hi⟩ => ⟨i.succ, by simpa only [Fin.cons_succ] using hi⟩) id
        Quot.sound ⟨key q h.1, key q' h.2⟩) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
      ((Continuous.finCons (A := fun _ => I) continuous_fst
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))⟩
  structMap_zero _ := Quot.ind fun _ =>
    Quot.sound ⟨Or.inl ⟨0, Or.inl (by simp only [Fin.cons_zero])⟩, Or.inr rfl⟩
  structMap_one _ := Quot.ind fun _ =>
    Quot.sound ⟨Or.inl ⟨0, Or.inr (by simp only [Fin.cons_zero])⟩, Or.inr rfl⟩
  structMap_base _ _ := Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩

variable {X} {Y : Type u} [TopologicalSpace Y]

/-- The map `S^n ∧ X_+ → S^n ∧ Y_+` induced by `f : X → Y`. -/
def suspensionSpaceMap (f : C(X, Y)) (n : ℕ) :
    C(suspensionSpace X n, suspensionSpace Y n) where
  toFun := Quot.lift (fun q => Quot.mk _ (q.1, Sum.map f id q.2)) fun q q' h =>
    Quot.sound ⟨h.1.imp id fun h => by simpa only [Sum.isRight_map] using h,
      h.2.imp id fun h => by simpa only [Sum.isRight_map] using h⟩
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp
    (continuous_fst.prodMk ((f.continuous.sumMap continuous_id).comp continuous_snd)))

/-- The map of prespectra induced by a continuous map `X → Y`. -/
def suspensionSpectrumMap (f : C(X, Y)) : suspensionSpectrum X ⟶ suspensionSpectrum Y :=
  ⟨suspensionSpaceMap f, fun _ => rfl, fun _ _ => Quot.ind fun _ => rfl⟩

/-- The suspension spectrum functor on unpointed spaces in the point-set model: a space `X`
goes to the spectrum with spaces `S^n ∧ X_+`, where `X_+` is `X` with a base point added, and a
one-point space goes to the sphere spectrum.

See more: gaitsgory-rozenblyum-vol1 p.96
See more: freed-hopkins-reflection-positivity-invertible-phases p.40
Convention: Spc and Sptr are presented by topological spaces and sequential prespectra; this is the point-set functor `X ↦ Σ^∞(X_+)` between the 1-categories, colimit preserving there. It is not a functor of ∞-categories: no weak equivalence is inverted. -/
def suspensionSpectrumFunctor : TopCat.{u} ⥤ Prespectrum.{u} where
  obj X := suspensionSpectrum X
  map f := suspensionSpectrumMap f.hom
  map_id _ := Hom.ext (funext fun _ => ContinuousMap.ext (Quot.ind fun ⟨_, y⟩ => by
    cases y <;> rfl))
  map_comp _ _ := Hom.ext (funext fun _ => ContinuousMap.ext (Quot.ind fun ⟨_, y⟩ => by
    cases y <;> rfl))

end Prespectrum

/-- A space is finite if it is homotopy equivalent to the realisation of a finite simplicial
set. -/
def TopCat.IsFiniteSpace (T : TopCat.{u}) : Prop :=
  ∃ K : SSet.{u}, K.Finite ∧ Nonempty (ContinuousMap.HomotopyEquiv T (SSet.toTop.obj K))

/-- A space together with a proof that it is finite. -/
structure BordSpaces where
  /-- The underlying space. -/
  carrier : TopCat.{u}
  /-- The space is finite. -/
  isFinite : carrier.IsFiniteSpace

namespace BordSpaces

/-- A cospan of spaces `U → T ← V`. -/
structure Cospan (U V : TopCat.{u}) where
  /-- The middle space `T`. -/
  apex : TopCat.{u}
  /-- The map `U → T`. -/
  left : C(U, apex)
  /-- The map `V → T`. -/
  right : C(V, apex)

/-- The identity cospan `U → U ← U`. -/
def Cospan.id (U : TopCat.{u}) : Cospan U U :=
  ⟨U, ContinuousMap.id U, ContinuousMap.id U⟩

/-- A cospan between finite spaces whose middle space is finite. -/
def Hom (U V : BordSpaces.{u}) : Type (u + 1) :=
  {T : Cospan U.carrier V.carrier // T.apex.IsFiniteSpace}

variable {U V W U' V' : TopCat.{u}}

/-- The composite of two cospans: the double mapping cylinder of `T ← V → T'`, which is the
homotopy pushout of the two middle spaces over `V`. -/
def Cospan.comp (T : Cospan U V) (T' : Cospan V W) : Cospan U W where
  apex := TopCat.of (Quot fun a b : T.apex ⊕ (V × I) ⊕ T'.apex => ∃ v : V,
    (a = .inr (.inl (v, 0)) ∧ b = .inl (T.right v)) ∨
      (a = .inr (.inl (v, 1)) ∧ b = .inr (.inr (T'.left v))))
  left := ⟨fun u => Quot.mk _ (.inl (T.left u)),
    continuous_quot_mk.comp (continuous_inl.comp T.left.continuous)⟩
  right := ⟨fun w => Quot.mk _ (.inr (.inr (T'.right w))),
    continuous_quot_mk.comp (continuous_inr.comp (continuous_inr.comp T'.right.continuous))⟩

/-- The disjoint union of two cospans. -/
def Cospan.tensor (T : Cospan U V) (T' : Cospan U' V') :
    Cospan (TopCat.of (U ⊕ U')) (TopCat.of (V ⊕ V')) where
  apex := TopCat.of (T.apex ⊕ T'.apex)
  left := ⟨Sum.map T.left T'.left, T.left.continuous.sumMap T'.left.continuous⟩
  right := ⟨Sum.map T.right T'.right, T.right.continuous.sumMap T'.right.continuous⟩

end BordSpaces
