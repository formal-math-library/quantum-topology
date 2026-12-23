import Canon.Bridge.Proofs.StableHomotopy.Borel
import Canon.Lemmas.CategoryTheory.PositivitySpanClasses
import Canon.Lemmas.StableHomotopy.ShiftOne
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Canon.Lemmas.StableHomotopy.SignLoopFunctor
import Canon.Other.Proofs.StableHomotopy.HomotopyPullback
import Canon.Other.Proofs.StableHomotopy.SymmetrySpectra
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift

/-!
# The two parts of the library' spans of theories

The twist by `γ` of the other part of the library is `Ω^σ` of the spaces one level up, so a span over it is a
span over `Ω^σ` with the positive spectrum moved up one level. The move has an inverse up to weak
equivalence, the other part of the library's desuspension, which has the space `E_q` in level `q + 1`. So the
homotopy categories of spans are equivalent and the bijectivity of a restriction passes between
them.

## Main definitions

* `GSpectrum.ofTwoBorel`, `GSpectrum.toTwoBorel`: the Borel spectra of the group of order two.
* `PositivitySpan.ofOtherSpan`: the functor of spans.

## Main statement

* `PositivitySpan.bijective_restrict_ofOtherSpan`: the transport of bijectivity.
-/

noncomputable section

open CategoryTheory
open scoped unitInterval

open Canon.StableHomotopy (BorelSpectrum TwoGroup signToTwo signToTwo_injective
  signToTwo_surjective gammaTwistFunctor borelEquivalences stableEquivalences)

namespace GSpectrum

/-- The isomorphism of `{±1}` with the group of order two. -/
def twoEquiv : ℤˣ ≃* TwoGroup :=
  MulEquiv.ofBijective signToTwo ⟨signToTwo_injective, signToTwo_surjective⟩

/-- A Borel spectrum of the group of order two, read as a spectrum with an action of `{±1}`. -/
def ofTwoBorel : BorelSpectrum TwoGroup ⥤ GSpectrum.{0} ℤˣ :=
  Action.res _ twoEquiv.toMonoidHom ⋙ ofBorel

/-- A spectrum with an action of `{±1}`, read as a Borel spectrum of the group of order two. -/
def toTwoBorel : GSpectrum.{0} ℤˣ ⥤ BorelSpectrum TwoGroup :=
  toBorel ⋙ Action.res _ twoEquiv.symm.toMonoidHom

/-- The weak equivalences correspond. -/
theorem borelEquivalences_toTwoBorel_iff {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y) :
    borelEquivalences TwoGroup (toTwoBorel.map f) ↔ borelWeakEquivalences ℤˣ f :=
  borelEquivalences_toBorel_iff f

/-- The weak equivalences correspond, backwards. -/
theorem borelWeakEquivalences_ofTwoBorel_iff {X Y : BorelSpectrum TwoGroup} (f : X ⟶ Y) :
    borelWeakEquivalences ℤˣ (ofTwoBorel.map f) ↔ borelEquivalences TwoGroup f :=
  (borelEquivalences_toBorel_iff (ofTwoBorel.map f)).symm

/-- Reading back and forth returns the spectrum. -/
def ofTwoBorelToTwoBorelIso : ofTwoBorel ⋙ toTwoBorel ≅ 𝟭 (BorelSpectrum TwoGroup) :=
  NatIso.ofComponents (fun X => Action.mkIso (Iso.refl _) fun g => by
    show SequentialSpectrum.toOther.map ((ofTwoBorel.obj X).actMap (twoEquiv.symm g)) ≫ 𝟙 _ =
      𝟙 _ ≫ X.ρ g
    rw [Category.comp_id, Category.id_comp]
    refine Eq.trans ?_ (congrArg X.ρ (twoEquiv.apply_symm_apply g))
    rfl) fun _ => Action.Hom.ext (Category.comp_id _ |>.trans (Category.id_comp _).symm)

/-- Reading forth and back returns the spectrum. -/
def toTwoBorelOfTwoBorelIso : toTwoBorel ⋙ ofTwoBorel ≅ 𝟭 (GSpectrum.{0} ℤˣ) :=
  NatIso.ofComponents (fun X =>
    { hom := Hom.mk (X := ofTwoBorel.obj (toTwoBorel.obj X)) (Y := X) (𝟙 X.toSequentialSpectrum)
        fun n g x => congrArg (fun h => X.act n h x) (twoEquiv.symm_apply_apply g)
      inv := Hom.mk (X := X) (Y := ofTwoBorel.obj (toTwoBorel.obj X)) (𝟙 X.toSequentialSpectrum)
        fun n g x => (congrArg (fun h => X.act n h x) (twoEquiv.symm_apply_apply g)).symm
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

end GSpectrum

namespace SequentialSpectrum

variable (E : Canon.StableHomotopy.Spectrum)

/-- The spaces one level up, the index written either way round. -/
def shiftOfOtherIso : ofOther.obj (E.shift 1) ≅ (ofOther.obj E).shiftOne where
  hom :=
    { app := fun q => E.levelCast (Nat.add_comm 1 q)
      app_base := fun q => E.levelCast_base _
      app_structMap := fun q t x =>
        E.levelCast_structureMap (Nat.add_comm 1 q) (Nat.add_comm 1 (q + 1)) t x }
  inv :=
    { app := fun q => E.levelCast (Nat.add_comm q 1)
      app_base := fun q => E.levelCast_base _
      app_structMap := fun q t x =>
        E.levelCast_structureMap (Nat.add_comm q 1) (Nat.add_comm (q + 1) 1) t x }
  hom_inv_id := hom_ext fun q x => E.levelCast_levelCast (Nat.add_comm 1 q) (Nat.add_comm q 1) x
  inv_hom_id := hom_ext fun q x => E.levelCast_levelCast (Nat.add_comm q 1) (Nat.add_comm 1 q) x

/-- The map of a spectrum to the desuspension of the spaces one level up: in level `0` the adjoint
of the structure map, above it the identity. -/
def toDesuspendShiftOne : E ⟶ (toOther.obj (ofOther.obj E).shiftOne).desuspend where
  app
    | 0 => ⟨fun x => ⟨⟨fun t => E.structureMap 0 (t, x),
          (E.structureMap 0).continuous.comp (continuous_id.prodMk continuous_const)⟩,
        E.structureMap_collapse 0 0 x (Or.inl rfl),
        E.structureMap_collapse 0 1 x (Or.inr (Or.inl rfl))⟩,
      Path.continuous_uncurry_iff.1 ((E.structureMap 0).continuous.comp
        (continuous_snd.prodMk continuous_fst))⟩
    | n + 1 => ContinuousMap.id _
  map_base
    | 0 => Path.ext (funext fun t => E.structureMap_collapse 0 t _ (Or.inr (Or.inr rfl)))
    | n + 1 => rfl
  comm
    | 0 => fun _ _ => rfl
    | n + 1 => fun _ _ => rfl

/-- A map of spectra commutes with the identifications of equal levels. -/
theorem app_levelCast {E F : Canon.StableHomotopy.Spectrum} (φ : E ⟶ F) {i j : ℕ} (e : i = j)
    (x : E.space i) : F.levelCast e (φ.app i x) = φ.app j (E.levelCast e x) := by
  subst e
  rfl

/-- Above level `0` the map to the desuspension is the identity. -/
theorem toDesuspendShiftOne_app {i q : ℕ} (e' : i = q + 1) (x : E.space i) :
    (toDesuspendShiftOne E).app i x =
      (toOther.obj (ofOther.obj E).shiftOne).desuspend.levelCast e'.symm (E.levelCast e' x) := by
  subst e'
  rfl

/-- A map of spectra read on the desuspensions. -/
def desuspendMap {E F : Canon.StableHomotopy.Spectrum} (φ : E ⟶ F) :
    E.desuspend ⟶ F.desuspend where
  app
    | 0 => (Canon.StableHomotopy.Spectrum.loopMap φ).app 0
    | n + 1 => φ.app n
  map_base
    | 0 => (Canon.StableHomotopy.Spectrum.loopMap φ).map_base 0
    | n + 1 => φ.map_base n
  comm
    | 0 => fun _ _ => rfl
    | n + 1 => φ.comm n

/-- The desuspension as a functor. -/
def desuspendFunctor : SequentialSpectrum.{0} ⥤ Canon.StableHomotopy.Spectrum where
  obj Z := (toOther.obj Z).desuspend
  map f := desuspendMap (toOther.map f)
  map_id Z := Canon.StableHomotopy.Spectrum.Hom.ext (funext fun n => by
    cases n
    · exact ContinuousMap.ext fun _ => Path.ext rfl
    · rfl)
  map_comp f g := Canon.StableHomotopy.Spectrum.Hom.ext (funext fun n => by
    cases n
    · exact ContinuousMap.ext fun _ => Path.ext rfl
    · rfl)

/-- The desuspension, one level up, is the spectrum. -/
def shiftOneDesuspendIso (Z : SequentialSpectrum.{0}) :
    Z ≅ (ofOther.obj (desuspendFunctor.obj Z)).shiftOne where
  hom :=
    { app := fun _ => ContinuousMap.id _
      app_base := fun _ => rfl
      app_structMap := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ContinuousMap.id _
      app_base := fun _ => rfl
      app_structMap := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Moving up one level reflects stable equivalences of the other part of the library. -/
theorem weakEquivalences_shiftOneMap_ofOther_iff {E F : Canon.StableHomotopy.Spectrum}
    (φ : E ⟶ F) :
    weakEquivalences (shiftOneMap (ofOther.map φ)) ↔ stableEquivalences φ := by
  have h : ofOther.map (Canon.StableHomotopy.Spectrum.shiftMap φ 1) ≫ (shiftOfOtherIso F).hom =
      (shiftOfOtherIso E).hom ≫ shiftOneMap (ofOther.map φ) :=
    hom_ext fun q x => app_levelCast φ (Nat.add_comm 1 q) x
  rw [← MorphismProperty.cancel_left_of_respectsIso weakEquivalences (shiftOfOtherIso E).hom, ← h,
    MorphismProperty.cancel_right_of_respectsIso weakEquivalences, ← stableEquivalences_toOther_iff]
  show stableEquivalences (Canon.StableHomotopy.Spectrum.shiftMap φ 1) ↔ _
  refine ⟨fun hs k => ?_, fun hs => Canon.StableHomotopy.Spectrum.shiftMap_mem hs 1⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = l - ((1 : ℕ) : ℤ) := ⟨k + 1, by push_cast; ring⟩
  have e : Canon.StableHomotopy.Spectrum.stableHomotopyMap φ (l - ((1 : ℕ) : ℤ)) ∘
      E.shiftHomotopyEquiv 1 l = F.shiftHomotopyEquiv 1 l ∘
        Canon.StableHomotopy.Spectrum.stableHomotopyMap
          (Canon.StableHomotopy.Spectrum.shiftMap φ 1) l := by
    funext c
    obtain ⟨a⟩ := c
    rfl
  rw [← (E.shiftHomotopyEquiv 1 l).bijective.of_comp_iff, e]
  exact (F.shiftHomotopyEquiv 1 l).bijective.comp (hs l)

end SequentialSpectrum

namespace PositivitySpan

open SequentialSpectrum (shiftOneMap ofOther toOther desuspendFunctor shiftOneDesuspendIso
  toDesuspendShiftOne shiftOfOtherIso)
open Canon.StableHomotopy (Spectrum)

/-- `Ω^σ` of the spaces one level up is the other part of the library's twist. -/
def twistIso (Y : Spectrum) :
    GSpectrum.ofTwoBorel.obj (gammaTwistFunctor.obj Y) ≅
      GSpectrum.signLoopFunctor.obj (ofOther.obj Y).shiftOne where
  hom := GSpectrum.Hom.mk
    (X := GSpectrum.ofTwoBorel.obj (gammaTwistFunctor.obj Y))
    (Y := GSpectrum.signLoopFunctor.obj (ofOther.obj Y).shiftOne)
    (show ofOther.obj (Y.shift 1).loop ⟶ ((ofOther.obj Y).shiftOne).loop from
      SequentialSpectrum.loopMap (shiftOfOtherIso Y).hom)
    fun n g (p : Path _ _) => Path.ext (funext fun t => by
      rcases Int.units_eq_one_or g with rfl | rfl <;> rfl)
  inv := GSpectrum.Hom.mk
    (Y := GSpectrum.ofTwoBorel.obj (gammaTwistFunctor.obj Y))
    (X := GSpectrum.signLoopFunctor.obj (ofOther.obj Y).shiftOne)
    (show ((ofOther.obj Y).shiftOne).loop ⟶ ofOther.obj (Y.shift 1).loop from
      SequentialSpectrum.loopMap (shiftOfOtherIso Y).inv)
    fun n g (p : Path _ _) => Path.ext (funext fun t => by
      rcases Int.units_eq_one_or g with rfl | rfl <;> rfl)
  hom_inv_id := GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q (p : Path _ _) =>
    Path.ext (funext fun t => Y.levelCast_levelCast (Nat.add_comm 1 q) (Nat.add_comm q 1) (p t)))
  inv_hom_id := GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q (p : Path _ _) =>
    Path.ext (funext fun t => Y.levelCast_levelCast (Nat.add_comm q 1) (Nat.add_comm 1 q) (p t)))

/-- The identification of the twists is natural. -/
theorem twistIso_hom_naturality {Y Y' : Spectrum} (φ : Y ⟶ Y') :
    GSpectrum.ofTwoBorel.map (gammaTwistFunctor.map φ) ≫ (twistIso Y').hom =
      (twistIso Y).hom ≫ GSpectrum.signLoopFunctor.map (shiftOneMap (ofOther.map φ)) := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q (p : Path _ _) =>
    Path.ext (funext fun t => ?_))
  exact SequentialSpectrum.app_levelCast φ (Nat.add_comm 1 q) (p t)

/-- A span of the other part of the library as a span of this one. -/
def ofOtherSpan :
    Canon.StableHomotopy.PositivitySpan gammaTwistFunctor ⥤
      PositivitySpan GSpectrum.signLoopFunctor where
  obj X :=
    { bulk := GSpectrum.ofTwoBorel.obj X.bulk
      boundary := GSpectrum.ofTwoBorel.obj X.boundary
      positive := (ofOther.obj X.positive).shiftOne
      incl := GSpectrum.ofTwoBorel.map X.incl
      proj := GSpectrum.ofTwoBorel.map X.proj ≫ (twistIso X.positive).hom }
  map {X Y} f :=
    { bulk := GSpectrum.ofTwoBorel.map f.bulk
      boundary := GSpectrum.ofTwoBorel.map f.boundary
      positive := shiftOneMap (ofOther.map f.positive)
      incl_comm := (GSpectrum.ofTwoBorel.map_comp _ _).symm.trans
        ((congrArg GSpectrum.ofTwoBorel.map f.incl_comm).trans (GSpectrum.ofTwoBorel.map_comp _ _))
      proj_comm := by
        rw [Category.assoc, ← twistIso_hom_naturality, ← Category.assoc,
          ← GSpectrum.ofTwoBorel.map_comp, f.proj_comm, GSpectrum.ofTwoBorel.map_comp,
          Category.assoc] }
  map_id X := Hom.ext (GSpectrum.ofTwoBorel.map_id _) (GSpectrum.ofTwoBorel.map_id _) rfl
  map_comp f g :=
    Hom.ext (GSpectrum.ofTwoBorel.map_comp _ _) (GSpectrum.ofTwoBorel.map_comp _ _) rfl

/-- The map into the other part of the library's twist of a desuspension. -/
def twistDesuspend (Z : SequentialSpectrum.{0}) :
    GSpectrum.toTwoBorel.obj (GSpectrum.signLoopFunctor.obj Z) ⟶
      gammaTwistFunctor.obj (desuspendFunctor.obj Z) :=
  GSpectrum.toTwoBorel.map (GSpectrum.signLoopFunctor.map (shiftOneDesuspendIso Z).hom ≫
      (twistIso (desuspendFunctor.obj Z)).inv) ≫
    GSpectrum.ofTwoBorelToTwoBorelIso.hom.app _

/-- The map into the twist of a desuspension is natural. -/
theorem twistDesuspend_naturality {Z Z' : SequentialSpectrum.{0}} (f : Z ⟶ Z') :
    GSpectrum.toTwoBorel.map (GSpectrum.signLoopFunctor.map f) ≫ twistDesuspend Z' =
      twistDesuspend Z ≫ gammaTwistFunctor.map (desuspendFunctor.map f) := by
  rw [twistDesuspend, twistDesuspend, Category.assoc]
  have hn := GSpectrum.ofTwoBorelToTwoBorelIso.hom.naturality
    (gammaTwistFunctor.map (desuspendFunctor.map f))
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [← hn, ← Category.assoc (GSpectrum.toTwoBorel.map _) (GSpectrum.toTwoBorel.map _),
    ← GSpectrum.toTwoBorel.map_comp, ← Category.assoc (GSpectrum.toTwoBorel.map _)
      (GSpectrum.toTwoBorel.map _), ← GSpectrum.toTwoBorel.map_comp]
  congr 2
  rw [← cancel_mono (twistIso (desuspendFunctor.obj Z')).hom]
  simp only [Category.assoc]
  rw [twistIso_hom_naturality, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- A span of this library as a span of the other. -/
def toOtherSpan :
    PositivitySpan GSpectrum.signLoopFunctor ⥤
      Canon.StableHomotopy.PositivitySpan gammaTwistFunctor where
  obj X :=
    { bulk := GSpectrum.toTwoBorel.obj X.bulk
      boundary := GSpectrum.toTwoBorel.obj X.boundary
      positive := desuspendFunctor.obj X.positive
      incl := GSpectrum.toTwoBorel.map X.incl
      proj := GSpectrum.toTwoBorel.map X.proj ≫ twistDesuspend X.positive }
  map {X Y} f :=
    { bulk := GSpectrum.toTwoBorel.map f.bulk
      boundary := GSpectrum.toTwoBorel.map f.boundary
      positive := desuspendFunctor.map f.positive
      incl_comm := (GSpectrum.toTwoBorel.map_comp _ _).symm.trans
        ((congrArg GSpectrum.toTwoBorel.map f.incl_comm).trans (GSpectrum.toTwoBorel.map_comp _ _))
      proj_comm := by
        rw [Category.assoc, ← twistDesuspend_naturality, ← Category.assoc,
          ← GSpectrum.toTwoBorel.map_comp, f.proj_comm, GSpectrum.toTwoBorel.map_comp,
          Category.assoc] }
  map_id X := Canon.StableHomotopy.PositivitySpan.hom_ext (GSpectrum.toTwoBorel.map_id _)
    (GSpectrum.toTwoBorel.map_id _) (desuspendFunctor.map_id _)
  map_comp f g := Canon.StableHomotopy.PositivitySpan.hom_ext (GSpectrum.toTwoBorel.map_comp _ _)
    (GSpectrum.toTwoBorel.map_comp _ _) (desuspendFunctor.map_comp _ _)

/-- A span of this library read in the other and back is isomorphic to it. -/
def toOtherOfOtherIso : toOtherSpan ⋙ ofOtherSpan ≅ 𝟭 (PositivitySpan GSpectrum.signLoopFunctor) :=
  NatIso.ofComponents (fun X =>
    { hom :=
        { bulk := GSpectrum.toTwoBorelOfTwoBorelIso.hom.app X.bulk
          boundary := GSpectrum.toTwoBorelOfTwoBorelIso.hom.app X.boundary
          positive := (shiftOneDesuspendIso X.positive).inv
          incl_comm := GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun _ _ => rfl)
          proj_comm := GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q x => by
            refine Path.ext (funext fun t => ?_)
            exact (toOther.obj X.positive).desuspend.levelCast_levelCast (Nat.add_comm q 1)
              (Nat.add_comm 1 q) _) }
      inv :=
        { bulk := GSpectrum.toTwoBorelOfTwoBorelIso.inv.app X.bulk
          boundary := GSpectrum.toTwoBorelOfTwoBorelIso.inv.app X.boundary
          positive := (shiftOneDesuspendIso X.positive).hom
          incl_comm := GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun _ _ => rfl)
          proj_comm := GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q x => by
            refine Path.ext (funext fun t => ?_)
            exact ((toOther.obj X.positive).desuspend.levelCast_levelCast (Nat.add_comm q 1)
              (Nat.add_comm 1 q) _).symm) }
      hom_inv_id := rfl
      inv_hom_id := rfl })
    fun _ => Hom.ext rfl rfl rfl

/-- A span of the other part of the library maps by a weak equivalence to itself read here and back. -/
def toOfOtherToOther :
    𝟭 (Canon.StableHomotopy.PositivitySpan gammaTwistFunctor) ⟶ ofOtherSpan ⋙ toOtherSpan where
  app X :=
    { bulk := GSpectrum.ofTwoBorelToTwoBorelIso.inv.app X.bulk
      boundary := GSpectrum.ofTwoBorelToTwoBorelIso.inv.app X.boundary
      positive := toDesuspendShiftOne X.positive
      incl_comm := GSpectrum.ofTwoBorelToTwoBorelIso.inv.naturality X.incl
      proj_comm := Action.Hom.ext (Canon.StableHomotopy.Spectrum.Hom.ext (funext fun q =>
        ContinuousMap.ext fun x => Path.ext (funext fun t =>
          SequentialSpectrum.toDesuspendShiftOne_app X.positive (Nat.add_comm 1 q) _))) }
  naturality X Y f := Canon.StableHomotopy.PositivitySpan.hom_ext
    (GSpectrum.ofTwoBorelToTwoBorelIso.inv.naturality f.bulk)
    (GSpectrum.ofTwoBorelToTwoBorelIso.inv.naturality f.boundary)
    (Canon.StableHomotopy.Spectrum.Hom.ext (funext fun n => by
      cases n
      · exact ContinuousMap.ext fun x => Path.ext (funext fun t =>
          (f.positive.comm 0 t x).symm)
      · rfl))

/-- The weak equivalences of spans of this library, for `Ω^σ`. -/
abbrev spanEquivalences : MorphismProperty (PositivitySpan GSpectrum.signLoopFunctor) :=
  weakEquivalences _ (GSpectrum.borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences

/-- The weak equivalences of spans of the other part of the library, for its twist. -/
abbrev otherSpanEquivalences :
    MorphismProperty (Canon.StableHomotopy.PositivitySpan gammaTwistFunctor) :=
  Canon.StableHomotopy.PositivitySpan.weakEquivalences _ (borelEquivalences TwoGroup)
    stableEquivalences

/-- Reading a span here preserves and reflects weak equivalences. -/
theorem spanEquivalences_ofOtherSpan_iff
    {X Y : Canon.StableHomotopy.PositivitySpan gammaTwistFunctor}
    (f : X ⟶ Y) : spanEquivalences (ofOtherSpan.map f) ↔ otherSpanEquivalences f :=
  Iff.and (GSpectrum.borelWeakEquivalences_ofTwoBorel_iff f.bulk)
    (Iff.and (GSpectrum.borelWeakEquivalences_ofTwoBorel_iff f.boundary)
      (SequentialSpectrum.weakEquivalences_shiftOneMap_ofOther_iff f.positive))

/-- The comparison of a span with itself read here and back is a weak equivalence. -/
theorem otherSpanEquivalences_toOfOtherToOther
    (X : Canon.StableHomotopy.PositivitySpan gammaTwistFunctor) :
    otherSpanEquivalences (toOfOtherToOther.app X) :=
  ⟨(GSpectrum.borelWeakEquivalences_ofTwoBorel_iff _).1
      (MorphismProperty.of_isIso (GSpectrum.borelWeakEquivalences ℤˣ)
        (GSpectrum.ofTwoBorel.map (GSpectrum.ofTwoBorelToTwoBorelIso.inv.app X.bulk))),
    (GSpectrum.borelWeakEquivalences_ofTwoBorel_iff _).1
      (MorphismProperty.of_isIso (GSpectrum.borelWeakEquivalences ℤˣ)
        (GSpectrum.ofTwoBorel.map (GSpectrum.ofTwoBorelToTwoBorelIso.inv.app X.boundary))),
    (SequentialSpectrum.weakEquivalences_shiftOneMap_ofOther_iff _).1
      (MorphismProperty.of_isIso SequentialSpectrum.weakEquivalences
        (shiftOneDesuspendIso (ofOther.obj X.positive).shiftOne).hom)⟩

/-- The functor of the homotopy categories of spans. -/
def hoOfOtherSpan : otherSpanEquivalences.Localization ⥤ spanEquivalences.Localization :=
  Localization.Construction.lift (ofOtherSpan ⋙ spanEquivalences.Q) fun _ _ f hf =>
    spanEquivalences.Q_inverts _ ((spanEquivalences_ofOtherSpan_iff f).2 hf)

/-- A span read in the other part of the library preserves weak equivalences. -/
theorem otherSpanEquivalences_toOtherSpan {X Y : PositivitySpan GSpectrum.signLoopFunctor}
    (f : X ⟶ Y) (hf : spanEquivalences f) : otherSpanEquivalences (toOtherSpan.map f) :=
  ⟨(GSpectrum.borelEquivalences_toTwoBorel_iff f.bulk).2 hf.1,
    (GSpectrum.borelEquivalences_toTwoBorel_iff f.boundary).2 hf.2.1,
    (SequentialSpectrum.weakEquivalences_shiftOneMap_ofOther_iff _).1 <|
      (MorphismProperty.arrow_mk_iso_iff SequentialSpectrum.weakEquivalences
        (Arrow.isoMk' _ _ (shiftOneDesuspendIso X.positive) (shiftOneDesuspendIso Y.positive)
          rfl)).1 hf.2.2⟩

/-- The functor of the homotopy categories of spans, backwards. -/
def hoToOtherSpan : spanEquivalences.Localization ⥤ otherSpanEquivalences.Localization :=
  Localization.Construction.lift (toOtherSpan ⋙ otherSpanEquivalences.Q) fun _ _ f hf =>
    otherSpanEquivalences.Q_inverts _ (otherSpanEquivalences_toOtherSpan f hf)

/-- The homotopy categories of spans of the two parts of the library are equivalent. -/
instance : hoOfOtherSpan.IsEquivalence := by
  let τ : otherSpanEquivalences.Q ⋙ 𝟭 _ ⟶
      otherSpanEquivalences.Q ⋙ hoOfOtherSpan ⋙ hoToOtherSpan :=
    { app := fun X => otherSpanEquivalences.Q.map (toOfOtherToOther.app X)
      naturality := fun X Y f => (otherSpanEquivalences.Q.map_comp _ _).symm.trans
        ((congrArg otherSpanEquivalences.Q.map (toOfOtherToOther.naturality f)).trans
          (otherSpanEquivalences.Q.map_comp _ _)) }
  have hτ : ∀ X, IsIso (τ.app X) := fun X =>
    otherSpanEquivalences.Q_inverts _ (otherSpanEquivalences_toOfOtherToOther X)
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  let e : spanEquivalences.Q ⋙ hoToOtherSpan ⋙ hoOfOtherSpan ≅ spanEquivalences.Q ⋙ 𝟭 _ :=
    NatIso.ofComponents (fun X => spanEquivalences.Q.mapIso (toOtherOfOtherIso.app X)) fun f =>
      (spanEquivalences.Q.map_comp _ _).symm.trans
        ((congrArg spanEquivalences.Q.map (toOtherOfOtherIso.hom.naturality f)).trans
          (spanEquivalences.Q.map_comp _ _))
  exact (CategoryTheory.Equivalence.mk hoOfOtherSpan hoToOtherSpan
    (Localization.liftNatIso otherSpanEquivalences.Q otherSpanEquivalences _ _ _ _ (asIso τ))
    (Localization.liftNatIso spanEquivalences.Q spanEquivalences _ _ _ _ e)).isEquivalence_functor

/-- A span of the other part of the library and the same span read here have the same restriction
bijectivity. -/
theorem bijective_restrict_ofOtherSpan
    {X Y Z : Canon.StableHomotopy.PositivitySpan gammaTwistFunctor} (r : Y ⟶ X)
    (hr : Function.Bijective fun x : otherSpanEquivalences.Q.obj X ⟶
        otherSpanEquivalences.Q.obj Z =>
      otherSpanEquivalences.Q.map r ≫ x) :
    Function.Bijective (restrict (ofOtherSpan.map r) :
      Classes (GSpectrum.borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences
        (ofOtherSpan.obj X) (ofOtherSpan.obj Z) → _) := by
  have hf := Functor.FullyFaithful.ofFullyFaithful hoOfOtherSpan
  let g : (otherSpanEquivalences.Q.obj X ⟶ otherSpanEquivalences.Q.obj Z) →
      Classes (GSpectrum.borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences
        (ofOtherSpan.obj X) (ofOtherSpan.obj Z) := fun x =>
    hoOfOtherSpan.map (X := otherSpanEquivalences.Q.obj X) (Y := otherSpanEquivalences.Q.obj Z) x
  let g' : (otherSpanEquivalences.Q.obj Y ⟶ otherSpanEquivalences.Q.obj Z) →
      Classes (GSpectrum.borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences
        (ofOtherSpan.obj Y) (ofOtherSpan.obj Z) := fun x =>
    hoOfOtherSpan.map (X := otherSpanEquivalences.Q.obj Y) (Y := otherSpanEquivalences.Q.obj Z) x
  have e : restrict (ofOtherSpan.map r) ∘ g =
      g' ∘ fun x : otherSpanEquivalences.Q.obj X ⟶ otherSpanEquivalences.Q.obj Z =>
        otherSpanEquivalences.Q.map r ≫ x :=
    funext fun x => (hoOfOtherSpan.map_comp (otherSpanEquivalences.Q.map r) x).symm
  have h' : Function.Bijective (restrict (ofOtherSpan.map r) ∘ g) :=
    e ▸ (hf.map_bijective (otherSpanEquivalences.Q.obj Y) (otherSpanEquivalences.Q.obj Z)).comp hr
  exact (Function.Bijective.of_comp_iff _
    (hf.map_bijective (otherSpanEquivalences.Q.obj X) (otherSpanEquivalences.Q.obj Z))).1 h'

/-- A constant span of the other part of the library reads as a constant span. -/
def ofOtherSpanConstantIso (T : Spectrum) :
    ofOtherSpan.obj (Canon.StableHomotopy.PositivitySpan.constant gammaTwistFunctor T) ≅
      constant GSpectrum.signLoopFunctor (ofOther.obj T).shiftOne where
  hom :=
    { bulk := (twistIso T).hom, boundary := (twistIso T).hom, positive := 𝟙 _
      incl_comm := (congrArg (· ≫ _) (GSpectrum.ofTwoBorel.map_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
      proj_comm := ((congrArg (_ ≫ ·) (GSpectrum.signLoopFunctor.map_id _)).trans
        ((Category.comp_id _).trans ((congrArg (· ≫ _) (GSpectrum.ofTwoBorel.map_id _)).trans
          (Category.id_comp _)))).trans (Category.comp_id _).symm }
  inv :=
    { bulk := (twistIso T).inv, boundary := (twistIso T).inv, positive := 𝟙 _
      incl_comm := (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (GSpectrum.ofTwoBorel.map_id _).symm))
      proj_comm := ((Category.id_comp _).trans (GSpectrum.signLoopFunctor.map_id _)).trans
        ((twistIso T).inv_hom_id.symm.trans (congrArg ((twistIso T).inv ≫ ·)
          ((Category.id_comp _).symm.trans
            (congrArg (· ≫ _) (GSpectrum.ofTwoBorel.map_id _).symm)))) }
  hom_inv_id := Hom.ext (Iso.hom_inv_id _) (Iso.hom_inv_id _) (Category.id_comp _)
  inv_hom_id := Hom.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _) (Category.id_comp _)

end PositivitySpan
