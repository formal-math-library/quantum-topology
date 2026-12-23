import Canon.Lemmas.CategoryTheory.StableSystem.Extend

/-!
# Functors between categories of stable systems

Let `G n : C n ⥤ D n` be linear functors between two sequences of linear categories that commute
with the functors of the sequences on classes `Q n` of objects. They take the systems with members
in these classes from some level on to systems, functorially. If each `G n` is fully faithful on
`Q n` with essential image `Q' n`, this is an equivalence with the systems with members in `Q' n`
from some level on.

## Main definitions

* `CategoryTheory.StableSystemCat.eventually`: members in given classes from some level on.
* `CategoryTheory.StableSystemCat.mapSystems`: the functor.

## Main results

* `CategoryTheory.StableSystemCat.exists_equivalence_eventually`
-/

noncomputable section

universe w v v' u u'

namespace CategoryTheory.StableSystemCat

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : ℕ → Type u'} [∀ n, Category.{v'} (D n)]
  [∀ n, Preadditive (D n)] [∀ n, Linear R (D n)] {F' : ∀ n, D n ⥤ D (n + 1)}
  [∀ n, (F' n).Additive] [∀ n, (F' n).Linear R]

variable (R F) in
/-- The systems whose members lie in given classes of objects from some level on. -/
def eventually (Q : ∀ n, ObjectProperty (C n)) : ObjectProperty (StableSystemCat R F) :=
  fun A => ∃ m, ∀ n, m ≤ n → Q n (StableSystem.obj A n)

variable {Q : ∀ n, ObjectProperty (C n)} (G : ∀ n, C n ⥤ D n)
  (θ : ∀ n, (Q n).ι ⋙ G n ⋙ F' n ≅ (Q n).ι ⋙ F n ⋙ G (n + 1))

/-- The comparison at an object of the class. -/
def comparison {n : ℕ} {X : C n} (hX : Q n X) :
    (F' n).obj ((G n).obj X) ≅ (G (n + 1)).obj ((F n).obj X) :=
  (θ n).app ⟨X, hX⟩

omit [∀ n, Preadditive (C n)] [∀ n, Preadditive (D n)] [∀ n, Linear R (C n)]
  [∀ n, Linear R (D n)] [∀ n, (F n).Additive] [∀ n, (F' n).Additive] [∀ n, (F n).Linear R]
  [∀ n, (F' n).Linear R] in
/-- The comparison is natural. -/
theorem comparison_naturality {n : ℕ} {X Y : C n} (hX : Q n X) (hY : Q n Y) (f : X ⟶ Y) :
    (F' n).map ((G n).map f) ≫ (comparison G θ hY).hom =
      (comparison G θ hX).hom ≫ (G (n + 1)).map ((F n).map f) :=
  (θ n).hom.naturality (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (ObjectProperty.homMk f)

/-- The images of the members of a system, stable from where the members lie in the classes. -/
def mapSystem (A : (eventually R F Q).FullSubcategory) : StableSystem F' where
  obj n := (G n).obj (StableSystem.obj A.obj n)
  start := max (StableSystem.start A.obj) A.property.choose
  iso n h := comparison G θ (A.property.choose_spec n ((le_max_right _ _).trans h)) ≪≫
    (G (n + 1)).mapIso (StableSystem.iso A.obj n ((le_max_left _ _).trans h))

variable [∀ n, (G n).Additive] [∀ n, (G n).Linear R]

/-- The images of the members of a family of maps. -/
def mapFamilies (A B : (eventually R F Q).FullSubcategory) :
    StableSystem.compatibleFamilies R A.obj B.obj →ₗ[R]
      StableSystem.compatibleFamilies R (mapSystem G θ A) (mapSystem G θ B) where
  toFun f := ⟨fun n => (G n).map (f.1 n), by
    obtain ⟨m, hf⟩ := f.2
    refine ⟨m, fun n hn hA hB => ?_⟩
    have h := comparison_naturality G θ (A.property.choose_spec n ((le_max_right _ _).trans hA))
      (B.property.choose_spec n ((le_max_right _ _).trans hB)) (f.1 n)
    have h' := hf n hn ((le_max_left _ _).trans hA) ((le_max_left _ _).trans hB)
    simp only [mapSystem, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.map_comp, h',
      Functor.map_comp]⟩
  map_add' f g := Subtype.ext (funext fun n => (G n).map_add)
  map_smul' r f := Subtype.ext (funext fun n => (G n).map_smul r (f.1 n))

/-- A family that vanishes from some level on has an image that does. -/
theorem mapFamilies_mem_eventuallyZero {A B : (eventually R F Q).FullSubcategory}
    {f : StableSystem.compatibleFamilies R A.obj B.obj}
    (hf : f ∈ StableSystem.eventuallyZero R A.obj B.obj) :
    mapFamilies G θ A B f ∈ StableSystem.eventuallyZero R (mapSystem G θ A) (mapSystem G θ B) := by
  obtain ⟨m, hm⟩ := hf
  exact ⟨m, fun n hn => (congrArg (G n).map (hm n hn)).trans ((G n).map_zero _ _)⟩

/-- The image of a map of systems. -/
def mapHom (A B : (eventually R F Q).FullSubcategory) :
    StableSystem.Hom R A.obj B.obj →ₗ[R]
      StableSystem.Hom R (mapSystem G θ A) (mapSystem G θ B) :=
  Submodule.mapQ _ _ (mapFamilies G θ A B) fun _ => mapFamilies_mem_eventuallyZero G θ

variable (R) in
/-- **The functor on systems** of functors that commute with those of the sequences. -/
def mapSystems : (eventually R F Q).FullSubcategory ⥤ StableSystemCat R F' where
  obj := mapSystem G θ
  map {A B} f := mapHom G θ A B f.hom
  map_id A := StableSystem.Hom.mk_congr fun n => (G n).map_id _
  map_comp {A B D} f g := by
    obtain ⟨f', hf⟩ := exists_germ_eq f.hom
    obtain ⟨g', hg⟩ := exists_germ_eq g.hom
    change mapHom G θ A D (f.hom ≫ g.hom) =
      StableSystem.Hom.comp (mapHom G θ A B f.hom) (mapHom G θ B D g.hom)
    rw [← hf, ← hg]
    exact StableSystem.Hom.mk_congr fun n => (G n).map_comp _ _

instance : (mapSystems R G θ).Additive where
  map_add {A B} _ _ := map_add (mapHom G θ A B) _ _

instance : (mapSystems R G θ).Linear R where
  map_smul {A B} _ _ := map_smul (mapHom G θ A B) _ _

section FullyFaithful

variable [∀ n, ((Q n).ι ⋙ G n).Faithful]

omit [∀ n, Preadditive (C n)] [∀ n, Preadditive (D n)] [∀ n, Linear R (C n)]
  [∀ n, Linear R (D n)] [∀ n, (G n).Additive] [∀ n, (G n).Linear R] in
/-- Maps between members in the class are equal if their images are. -/
theorem eq_of_map_eq {n : ℕ} {X Y : C n} (hX : Q n X) (hY : Q n Y) {f g : X ⟶ Y}
    (h : (G n).map f = (G n).map g) : f = g := by
  let X' : (Q n).FullSubcategory := ⟨X, hX⟩
  let Y' : (Q n).FullSubcategory := ⟨Y, hY⟩
  let f' : X' ⟶ Y' := ObjectProperty.homMk f
  let g' : X' ⟶ Y' := ObjectProperty.homMk g
  exact congrArg (fun q => q.hom) (((Q n).ι ⋙ G n).map_injective (show
    ((Q n).ι ⋙ G n).map f' = ((Q n).ι ⋙ G n).map g' from h))

/-- Faithful functors give a faithful functor on systems. -/
theorem faithful_mapSystems : (mapSystems R G θ).Faithful where
  map_injective {A B} f g h := by
    obtain ⟨f', hf⟩ := exists_germ_eq f.hom
    obtain ⟨g', hg⟩ := exists_germ_eq g.hom
    refine ObjectProperty.hom_ext _ (hf.symm.trans (Eq.trans ?_ hg))
    have h' : mapHom G θ A B f.hom = mapHom G θ A B g.hom := h
    rw [← hf, ← hg] at h'
    obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1 h'
    obtain ⟨a, ha⟩ := A.property
    obtain ⟨b, hb⟩ := B.property
    exact StableSystem.Hom.mk_eq_mk.2 ⟨m + a + b, fun n hn =>
      eq_of_map_eq G (ha n (by omega)) (hb n (by omega)) (hm n (by omega))⟩

variable [∀ n, ((Q n).ι ⋙ G n).Full]

omit [∀ n, Preadditive (C n)] [∀ n, Preadditive (D n)] [∀ n, Linear R (C n)]
  [∀ n, Linear R (D n)] [∀ n, (G n).Additive] [∀ n, (G n).Linear R]
  [∀ n, ((Q n).ι ⋙ G n).Faithful] in
/-- Maps between the images of members in the class come from maps between the members. -/
theorem exists_map_eq {n : ℕ} {X Y : C n} (hX : Q n X) (hY : Q n Y)
    (g : (G n).obj X ⟶ (G n).obj Y) : ∃ f, (G n).map f = g := by
  let X' : (Q n).FullSubcategory := ⟨X, hX⟩
  let Y' : (Q n).FullSubcategory := ⟨Y, hY⟩
  obtain ⟨f, hf⟩ := ((Q n).ι ⋙ G n).map_surjective (X := X') (Y := Y') g
  exact ⟨f.hom, hf⟩

/-- Fully faithful functors give a full functor on systems. -/
theorem full_mapSystems : (mapSystems R G θ).Full where
  map_surjective {A B} g := by
    classical
    obtain ⟨⟨g, m, hg⟩, rfl⟩ := exists_germ_eq g
    have hA := A.property.choose_spec
    have hB := B.property.choose_spec
    let a := A.property.choose
    let b := B.property.choose
    let g' (n : ℕ) : (G n).obj (StableSystem.obj A.obj n) ⟶ (G n).obj (StableSystem.obj B.obj n) :=
      g n
    let f (n : ℕ) : StableSystem.obj A.obj n ⟶ StableSystem.obj B.obj n :=
      if h : a ≤ n ∧ b ≤ n then (exists_map_eq G (hA n h.1) (hB n h.2) (g' n)).choose else 0
    have hf (n : ℕ) (h : a + b ≤ n) : (G n).map (f n) = g' n := by
      have h' : a ≤ n ∧ b ≤ n := ⟨by omega, by omega⟩
      rw [show f n = _ from dif_pos h']
      exact (exists_map_eq G (hA n h'.1) (hB n h'.2) (g' n)).choose_spec
    have hfc : f ∈ StableSystem.compatibleFamilies R A.obj B.obj := by
      refine ⟨m + a + b, fun n hn hsA hsB => ?_⟩
      let i := StableSystem.iso A.obj n hsA
      let j := StableSystem.iso B.obj n hsB
      have h₂ : (F' n).map (g' n) ≫ (comparison G θ (hB n (by omega))).hom ≫
            (G (n + 1)).map j.hom =
          ((comparison G θ (hA n (by omega))).hom ≫ (G (n + 1)).map i.hom) ≫ g' (n + 1) :=
        hg n (by omega) (max_le hsA (by omega)) (max_le hsB (by omega))
      rw [← hf n (by omega), ← hf (n + 1) (by omega), ← Category.assoc,
        comparison_naturality G θ (hA n (by omega)) (hB n (by omega)), Category.assoc,
        Category.assoc, cancel_epi, ← Functor.map_comp, ← Functor.map_comp] at h₂
      have h₄ : i.inv ≫ (F n).map (f n) ≫ j.hom = f (n + 1) :=
        eq_of_map_eq G (hA _ (by omega)) (hB _ (by omega)) (by
          rw [Functor.map_comp, h₂, ← Functor.map_comp, Iso.inv_hom_id_assoc])
      exact (Iso.inv_comp_eq _).1 h₄
    exact ⟨ObjectProperty.homMk (germ ⟨f, hfc⟩),
      StableSystem.Hom.mk_eq_mk.2 ⟨a + b, fun n hn => hf n hn⟩⟩

include θ in
/-- **An equivalence of systems.** Functors that are equivalences between two sequences of classes
of objects and commute with the functors of the sequences give an equivalence between the systems
with members in these classes from some level on. -/
theorem exists_equivalence_eventually [∀ n, Nonempty (C n)] {Q' : ∀ n, ObjectProperty (D n)}
    (hQ : ∀ n X, Q n X → Q (n + 1) ((F n).obj X)) (hG : ∀ n X, Q n X → Q' n ((G n).obj X))
    (hes : ∀ n Y, Q' n Y → ∃ X, Q n X ∧ Nonempty ((G n).obj X ≅ Y)) :
    ∃ (E : (eventually R F Q).FullSubcategory ≌ (eventually R F' Q').FullSubcategory)
      (_ : E.functor.Additive) (_ : E.functor.Linear R),
      ∀ A n, StableSystem.obj (E.functor.obj A).obj n = (G n).obj (StableSystem.obj A.obj n) := by
  classical
  let Φ : (eventually R F Q).FullSubcategory ⥤ (eventually R F' Q').FullSubcategory :=
    ObjectProperty.lift _ (mapSystems R G θ) fun A =>
      ⟨A.property.choose, fun n hn => hG n _ (A.property.choose_spec n hn)⟩
  have hfaithful : (mapSystems R G θ).Faithful := faithful_mapSystems G θ
  have hfull : (mapSystems R G θ).Full := full_mapSystems G θ
  have : Φ.Additive := ⟨fun {A B f g} => ObjectProperty.hom_ext _ (mapSystems R G θ).map_add⟩
  have : Φ.Linear R := ⟨fun {A B} f r => ObjectProperty.hom_ext _ ((mapSystems R G θ).map_smul r f)⟩
  have : Φ.EssSurj := ⟨fun B => by
    obtain ⟨m, hm⟩ := B.property
    let X (n : ℕ) : C n := if h : m ≤ n then (hes n _ (hm n h)).choose else Classical.arbitrary _
    have hX (n : ℕ) (h : m ≤ n) : Q n (X n) ∧
        Nonempty ((G n).obj (X n) ≅ StableSystem.obj B.obj n) := by
      rw [show X n = _ from dif_pos h]
      exact (hes n _ (hm n h)).choose_spec
    have hi (n : ℕ) (h : m + StableSystem.start B.obj ≤ n) :
        Nonempty ((F n).obj (X n) ≅ X (n + 1)) := by
      obtain ⟨e⟩ := (hX n (by omega)).2
      obtain ⟨e'⟩ := (hX (n + 1) (by omega)).2
      let V : (Q (n + 1)).FullSubcategory := ⟨(F n).obj (X n), hQ n _ (hX n (by omega)).1⟩
      let W : (Q (n + 1)).FullSubcategory := ⟨X (n + 1), (hX (n + 1) (by omega)).1⟩
      let i : ((Q (n + 1)).ι ⋙ G (n + 1)).obj V ≅ ((Q (n + 1)).ι ⋙ G (n + 1)).obj W :=
        (comparison G θ (hX n (by omega)).1).symm ≪≫ (F' n).mapIso e ≪≫
          StableSystem.iso B.obj n (by omega) ≪≫ e'.symm
      exact ⟨(Q (n + 1)).ι.mapIso (((Q (n + 1)).ι ⋙ G (n + 1)).preimageIso i)⟩
    let A : StableSystem F := ⟨X, m + StableSystem.start B.obj, fun n h => (hi n h).some⟩
    let A' : (eventually R F Q).FullSubcategory := ⟨A, m, fun n h => (hX n h).1⟩
    let n := m + StableSystem.start B.obj + A'.property.choose
    obtain ⟨e⟩ := (hX n (by omega)).2
    obtain ⟨i⟩ := nonempty_iso_of_iso (R := R) (A := mapSystem G θ A') (B := B.obj) (n := n)
      (max_le (by change m + StableSystem.start B.obj ≤ n; omega) (by omega)) (by omega) e
    exact ⟨A', ⟨ObjectProperty.isoMk _ i⟩⟩⟩
  have : Φ.Full := .of_comp_faithful_iso (ObjectProperty.liftCompιIso _ (mapSystems R G θ) _)
  have : Φ.Faithful := .of_comp_iso (ObjectProperty.liftCompιIso _ (mapSystems R G θ) _)
  have : Φ.IsEquivalence := {}
  exact ⟨Φ.asEquivalence, ‹Φ.Additive›, ‹Φ.Linear R›, fun _ _ => rfl⟩

end FullyFaithful

end CategoryTheory.StableSystemCat

end
