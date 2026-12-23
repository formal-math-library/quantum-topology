import Canon.Lemmas.ComplementaryLemmas.UnitObject.WeakColimit
import Canon.Lemmas.SSet.NerveCocartesianEdge
import Canon.Lemmas.SSet.NerveTruncation
import Canon.Lemmas.InfinityCat.LMInert

/-!
# The associative operad has no unit object over pointed sets

Adding one letter is a functor on the associative operad, and it is the sum with an object over
`⟨1⟩`.  An edge from an object over `⟨0⟩` to an object over `⟨1⟩` is not an operadic colimit of its
source over finite pointed sets: after adding a letter, the two products of two letters have the
same restriction along it, though they are different.

## Main results

* `ComplementaryLemmas.UnitObject.exists_isConcatWith`: adding a letter is the sum with an object.
* `ComplementaryLemmas.UnitObject.not_isOperadicColimitDiagram_assProj`: there is no unit object.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace ComplementaryLemmas.UnitObject

open FinPointed

section Letters

variable {l m n : ℕ}

/-- A partial map with one further letter that is kept. -/
def addLetter (φ : Fin m → Option (Fin n)) : Fin (m + 1) → Option (Fin (n + 1)) :=
  Fin.addCases (fun i => (φ i).map (Fin.castAdd 1)) fun i => some (Fin.natAdd n i)

/-- The fibres of a map with one further letter that is kept. -/
def addFibre (φ : Fin n → List (Fin m)) : Fin (n + 1) → List (Fin (m + 1)) :=
  Fin.addCases (fun j => (φ j).map (Fin.castAdd 1)) fun j => [Fin.natAdd m j]

/-- A partial map with a further letter, at the old letters. -/
theorem addLetter_castAdd (φ : Fin m → Option (Fin n)) (i : Fin m) :
    addLetter φ (Fin.castAdd 1 i) = (φ i).map (Fin.castAdd 1) :=
  Fin.addCases_left i

/-- A partial map with a further letter, at the new letter. -/
theorem addLetter_natAdd (φ : Fin m → Option (Fin n)) (i : Fin 1) :
    addLetter φ (Fin.natAdd m i) = some (Fin.natAdd n i) :=
  Fin.addCases_right i

/-- The fibres over the old letters. -/
theorem addFibre_castAdd (φ : Fin n → List (Fin m)) (j : Fin n) :
    addFibre φ (Fin.castAdd 1 j) = (φ j).map (Fin.castAdd 1) :=
  Fin.addCases_left j

/-- The fibre over the new letter. -/
theorem addFibre_natAdd (φ : Fin n → List (Fin m)) (j : Fin 1) :
    addFibre φ (Fin.natAdd n j) = [Fin.natAdd m j] :=
  Fin.addCases_right j

/-- Forgetting the last letter keeps the others. -/
theorem collapseLeft_castAdd (i : Fin m) :
    (collapseLeft m 1).hom.toFun (some (Fin.castAdd 1 i)) = some i :=
  Fin.addCases_left (motive := fun _ => Option (Fin m)) (left := some) (right := fun _ => none) i

/-- Forgetting the last letter sends it to the base point. -/
theorem collapseLeft_natAdd (i : Fin 1) :
    (collapseLeft m 1).hom.toFun (some (Fin.natAdd m i)) = none :=
  Fin.addCases_right (motive := fun _ => Option (Fin m)) (left := some) (right := fun _ => none) i

/-- Keeping the last letter only sends the others to the base point. -/
theorem collapseRight_castAdd (i : Fin m) :
    (collapseRight m 1).hom.toFun (some (Fin.castAdd 1 i)) = none :=
  Fin.addCases_left (motive := fun _ => Option (Fin 1)) (left := fun _ => none) (right := some) i

/-- Keeping the last letter only keeps it. -/
theorem collapseRight_natAdd (i : Fin 1) :
    (collapseRight m 1).hom.toFun (some (Fin.natAdd m i)) = some i :=
  Fin.addCases_right (motive := fun _ => Option (Fin 1)) (left := fun _ => none) (right := some) i

/-- The new letter is none of the old ones. -/
theorem castAdd_ne_natAdd (i : Fin m) (j : Fin 1) : Fin.castAdd 1 i ≠ Fin.natAdd m j :=
  fun h => absurd (congrArg Fin.val h) (by simp; omega)

/-- A morphism of the associative operad with one further letter that is kept. -/
def addHom (f : Ass.Hom m n) : Ass.Hom (m + 1) (n + 1) where
  toFinPointed := ofPartial (addLetter fun i => f.toFinPointed.hom.toFun (some i))
  fibre := addFibre f.fibre
  nodup j := by
    induction j using Fin.addCases with
    | left j =>
      rw [addFibre_castAdd]
      exact (f.nodup j).map (Fin.castAdd_injective _ _)
    | right j =>
      rw [addFibre_natAdd]
      exact List.nodup_singleton _
  mem_fibre i j := by
    change i ∈ addFibre f.fibre j ↔
      addLetter (fun i => f.toFinPointed.hom.toFun (some i)) i = some j
    induction i using Fin.addCases with
    | left i =>
      rw [addLetter_castAdd]
      induction j using Fin.addCases with
      | left j =>
        rw [addFibre_castAdd, List.mem_map_of_injective (Fin.castAdd_injective _ _), f.mem_fibre,
          ← Option.map_some, (Option.map_injective (Fin.castAdd_injective _ _)).eq_iff]
      | right j =>
        rw [addFibre_natAdd, List.mem_singleton, Option.map_eq_some_iff]
        exact ⟨fun h => (castAdd_ne_natAdd _ _ h).elim,
          fun ⟨_, _, h⟩ => (castAdd_ne_natAdd _ _ h).elim⟩
    | right i =>
      rw [addLetter_natAdd, Option.some.injEq]
      induction j using Fin.addCases with
      | left j =>
        rw [addFibre_castAdd, List.mem_map]
        exact ⟨fun ⟨_, _, h⟩ => (castAdd_ne_natAdd _ _ h).elim,
          fun h => (castAdd_ne_natAdd _ _ h.symm).elim⟩
      | right j =>
        obtain rfl := Subsingleton.elim (α := Fin 1) i j
        rw [addFibre_natAdd, List.mem_singleton]
        simp

/-- The morphism that forgets the last letter. -/
def forgetLast (m : ℕ) : Ass.Hom (m + 1) m where
  toFinPointed := collapseLeft m 1
  fibre j := [Fin.castAdd 1 j]
  nodup _ := List.nodup_singleton _
  mem_fibre i j := by
    rw [List.mem_singleton]
    induction i using Fin.addCases with
    | left i =>
      rw [collapseLeft_castAdd, (Fin.castAdd_injective _ _).eq_iff]
      exact (Option.some_injective _).eq_iff.symm
    | right i =>
      rw [collapseLeft_natAdd]
      exact ⟨fun h => (castAdd_ne_natAdd _ _ h.symm).elim, fun h => absurd h nofun⟩

/-- The morphism that keeps the last letter only. -/
def keepLast (m : ℕ) : Ass.Hom (m + 1) 1 where
  toFinPointed := collapseRight m 1
  fibre j := [Fin.natAdd m j]
  nodup _ := List.nodup_singleton _
  mem_fibre i j := by
    rw [List.mem_singleton]
    induction i using Fin.addCases with
    | left i =>
      rw [collapseRight_castAdd]
      exact ⟨fun h => (castAdd_ne_natAdd _ _ h).elim, fun h => absurd h nofun⟩
    | right i =>
      obtain rfl := Subsingleton.elim (α := Fin 1) i j
      rw [collapseRight_natAdd]
      simp

/-- Pointed maps that agree on all letters are equal. -/
theorem finPointed_hom_ext {f g : FinPointed.of m ⟶ FinPointed.of n}
    (h : ∀ i : Fin m, f.hom.toFun (some i) = g.hom.toFun (some i)) : f = g :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => exact f.hom.map_point.trans g.hom.map_point.symm
    | some i => exact h i))

end Letters

variable {l m n : Assoc}

/-- Adding a letter to the identity. -/
theorem addHom_id (m : Assoc) : addHom (𝟙 m) = 𝟙 (show Assoc from (show ℕ from m) + 1) := by
  refine Ass.Hom.ext (finPointed_hom_ext fun i => ?_) (funext fun j => ?_)
  · induction i using Fin.addCases with
    | left i => exact addLetter_castAdd _ i
    | right i => exact addLetter_natAdd _ i
  · induction j using Fin.addCases with
    | left j => exact addFibre_castAdd _ j
    | right j => exact addFibre_natAdd _ j

/-- Adding a letter to a composite. -/
theorem addHom_comp (f : l ⟶ m) (g : m ⟶ n) : addHom (f ≫ g) =
    (show (show Assoc from (show ℕ from l) + 1) ⟶ (show Assoc from (show ℕ from m) + 1) from
      addHom f) ≫ addHom g := by
  refine Ass.Hom.ext (finPointed_hom_ext fun i => ?_) (funext fun j => ?_)
  · change addLetter (fun i => g.toFinPointed.hom.toFun (f.toFinPointed.hom.toFun (some i))) i =
      (addLetter (fun i => f.toFinPointed.hom.toFun (some i)) i).bind
        (addLetter fun i => g.toFinPointed.hom.toFun (some i))
    induction i using Fin.addCases with
    | left i =>
      refine (addLetter_castAdd _ _).trans (Eq.trans ?_
        (congrArg (Option.bind · _) (addLetter_castAdd _ _)).symm)
      cases f.toFinPointed.hom.toFun (some i) with
      | none => exact congrArg _ g.toFinPointed.hom.map_point
      | some k =>
        exact (addLetter_castAdd (m := m) (fun i => g.toFinPointed.hom.toFun (some i)) k).symm
    | right i =>
      refine (addLetter_natAdd _ _).trans (Eq.trans ?_
        (congrArg (Option.bind · _) (addLetter_natAdd _ _)).symm)
      exact (addLetter_natAdd (m := m) (fun i => g.toFinPointed.hom.toFun (some i)) i).symm
  · change addFibre (fun k => (g.fibre k).flatMap f.fibre) j =
      (addFibre g.fibre j).flatMap (addFibre f.fibre)
    induction j using Fin.addCases with
    | left j =>
      refine (addFibre_castAdd _ _).trans (Eq.trans ?_
        (congrArg (List.flatMap _ ·) (addFibre_castAdd _ _)).symm)
      rw [List.map_flatMap, List.flatMap_map]
      exact congrArg (List.flatMap · _) (funext fun k => (addFibre_castAdd _ k).symm)
    | right j =>
      refine (addFibre_natAdd _ _).trans (Eq.trans ?_
        (congrArg (List.flatMap _ ·) (addFibre_natAdd _ _)).symm)
      rw [List.flatMap_singleton]
      exact (addFibre_natAdd _ _).symm

/-- The functor that adds one letter to the objects of the associative operad. -/
def addPoint : Assoc ⥤ Assoc where
  obj m := (show ℕ from m) + 1
  map f := addHom f
  map_id := addHom_id
  map_comp := addHom_comp

/-- The transformation that forgets the added letter. -/
def forgetTrans : addPoint ⟶ 𝟭 Assoc where
  app m := forgetLast m
  naturality m n f := by
    refine Ass.Hom.ext (finPointed_hom_ext fun i => ?_) (funext fun j => ?_)
    · change (collapseLeft n 1).hom.toFun
          (addLetter (fun i => f.toFinPointed.hom.toFun (some i)) i) =
        f.toFinPointed.hom.toFun ((collapseLeft m 1).hom.toFun (some i))
      induction i using Fin.addCases with
      | left i =>
        refine (congrArg _ (addLetter_castAdd _ _)).trans (Eq.trans ?_
          (congrArg _ (collapseLeft_castAdd _)).symm)
        cases f.toFinPointed.hom.toFun (some i) with
        | none => rfl
        | some k => exact collapseLeft_castAdd _
      | right i =>
        refine (congrArg _ (addLetter_natAdd _ _)).trans ((collapseLeft_natAdd _).trans
          (Eq.trans ?_ (congrArg _ (collapseLeft_natAdd _)).symm))
        exact f.toFinPointed.hom.map_point.symm
    · change [Fin.castAdd 1 j].flatMap (addFibre f.fibre) =
        (f.fibre j).flatMap fun j => [Fin.castAdd 1 j]
      rw [List.flatMap_singleton]
      exact (addFibre_castAdd _ _).trans List.map_eq_flatMap

/-- The transformation that keeps the added letter only. -/
def keepTrans : addPoint ⟶ (Functor.const Assoc).obj (show Assoc from (1 : ℕ)) where
  app m := keepLast m
  naturality m n f := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine Ass.Hom.ext (finPointed_hom_ext fun i => ?_) (funext fun j => ?_)
    · change (collapseRight n 1).hom.toFun
          (addLetter (fun i => f.toFinPointed.hom.toFun (some i)) i) =
        (collapseRight m 1).hom.toFun (some i)
      induction i using Fin.addCases with
      | left i =>
        refine (congrArg _ (addLetter_castAdd _ _)).trans (Eq.trans ?_
          (collapseRight_castAdd _).symm)
        cases f.toFinPointed.hom.toFun (some i) with
        | none => rfl
        | some k => exact collapseRight_castAdd _
      | right i =>
        exact (congrArg _ (addLetter_natAdd _ _)).trans ((collapseRight_natAdd _).trans
          (collapseRight_natAdd _).symm)
    · change [Fin.natAdd n j].flatMap (addFibre f.fibre) = [Fin.natAdd m j]
      rw [List.flatMap_singleton]
      exact addFibre_natAdd _ _

/-- A morphism of the associative operad over an inert map is coCartesian over pointed sets. -/
theorem isCoCartesian_of_inert {a b : Assoc} (f : a ⟶ b) (hf : inert (Ass.toFinPointed.map f))
    ⦃z : Assoc⦄ (g : a ⟶ z) (w : Ass.toFinPointed.obj b ⟶ Ass.toFinPointed.obj z)
    (hw : Ass.toFinPointed.map f ≫ w = Ass.toFinPointed.map g) :
    ∃! h : b ⟶ z, Ass.toFinPointed.map h = w ∧ f ≫ h = g := by
  obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ :=
    LM.isCoCartesian_of_inert (Ass.toLM.map f) hf (Ass.toLM.map g) w hw
  exact ⟨h.toAss, ⟨h₁, congrArg LM.Hom.toAss h₂⟩, fun h' hh =>
    congrArg LM.Hom.toAss (hu (Ass.toLM.map h') ⟨hh.1, LM.Hom.ext hh.2⟩)⟩

/-- The map `Assoc^⊗ × Δ¹ → Assoc^⊗` of a transformation between functors. -/
def cylinder {F G : Assoc ⥤ Assoc} (α : F ⟶ G) : assNerve.{u} ⊗ Δ[1] ⟶ assNerve.{u} where
  app _ := ↾fun z => ULift.up ((z.1.down.prod'
    (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor) ⋙ NerveTruncation.cylinderFunctor α)
  naturality _ _ _ := rfl

variable {F G : Assoc ⥤ Assoc} (α : F ⟶ G)

/-- The cylinder starts at the source of the transformation. -/
theorem ι₀_cylinder : ι₀ ≫ cylinder.{u} α = uliftFunctor.map (nerveMap F) := by
  ext d x
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  change 𝟙 _ ≫ F.map (x.down.map f) = _
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The cylinder ends at the target of the transformation. -/
theorem ι₁_cylinder : ι₁ ≫ cylinder.{u} α = uliftFunctor.map (nerveMap G) := by
  ext d x
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  change 𝟙 _ ≫ G.map (x.down.map f) = _
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The edges of the cylinder over the vertices are the components of the transformation. -/
theorem natTransComponent_cylinder (m : Assoc) :
    natTransComponent (cylinder.{u} α) (ULift.up (ComposableArrows.mk₀ m)) =
      ULift.up (ComposableArrows.mk₁ (α.app m)) := by
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  change α.app m ≫ G.map (𝟙 m) = 𝟙 _ ≫ α.app m ≫ 𝟙 _
  simp

/-- Adding a letter keeps active morphisms active. -/
theorem isActive_addHom {m n : ℕ} (f : Ass.Hom m n) (hf : IsActive f.toFinPointed) :
    IsActive (addHom f).toFinPointed := by
  rintro (_ | i) h
  · rfl
  · change addLetter (fun i => f.toFinPointed.hom.toFun (some i)) i = none at h
    induction i using Fin.addCases with
    | left i =>
      rw [addLetter_castAdd, Option.map_eq_none_iff] at h
      exact absurd (hf _ h) nofun
    | right i =>
      rw [addLetter_natAdd] at h
      exact absurd h nofun

/-- Forgetting the last letter is inert. -/
theorem inert_collapseLeft (m : ℕ) : inert (collapseLeft m 1) := by
  refine fun j => ⟨some (Fin.castAdd 1 j), collapseLeft_castAdd j, ?_⟩
  rintro (_ | i) h
  · exact absurd h nofun
  · induction i using Fin.addCases with
    | left i =>
      rw [← Option.some_injective _ ((collapseLeft_castAdd i).symm.trans h)]
    | right i => exact absurd ((collapseLeft_natAdd i).symm.trans h) nofun

/-- Keeping the last letter only is inert. -/
theorem inert_collapseRight (m : ℕ) : inert (collapseRight m 1) := by
  refine fun j => ⟨some (Fin.natAdd m j), collapseRight_natAdd j, ?_⟩
  rintro (_ | i) h
  · exact absurd h nofun
  · induction i using Fin.addCases with
    | left i => exact absurd ((collapseRight_castAdd i).symm.trans h) nofun
    | right i =>
      rw [← Option.some_injective _ ((collapseRight_natAdd i).symm.trans h)]

/-- Adding a letter is the functor `• ⊕ ⟨1⟩` of the associative operad. -/
theorem exists_isConcatWith :
    ∃ T : (activeSubcategory (assProj.{u} ≫ 𝟙 _) : SSet.{u}) ⟶ activeSubcategory (assProj ≫ 𝟙 _),
      T ≫ (activeSubcategory (assProj ≫ 𝟙 _)).ι =
        (activeSubcategory (assProj ≫ 𝟙 _)).ι ≫ uliftFunctor.map (nerveMap addPoint) ∧
      IsConcatWith (assProj ≫ 𝟙 _)
        (ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ)))) T := by
  obtain ⟨T, hT⟩ := exists_lift_activeSubcategory (r := assProj.{u} ≫ 𝟙 _)
    ((activeSubcategory (assProj ≫ 𝟙 _)).ι ≫ uliftFunctor.map (nerveMap addPoint)) fun e =>
      isActive_addHom _ (isActiveOver_of_activeSubcategory e)
  refine ⟨T, hT, (activeSubcategory (assProj ≫ 𝟙 _)).ι ▷ Δ[1] ≫ cylinder forgetTrans,
    (activeSubcategory (assProj ≫ 𝟙 _)).ι ▷ Δ[1] ≫ cylinder keepTrans, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · rw [ι₀_comp_assoc, ι₀_cylinder, hT]
  · rw [ι₀_comp_assoc, ι₀_cylinder, hT]
  · rw [ι₁_comp_assoc, ι₁_cylinder]
    rfl
  · rw [ι₁_comp_assoc, ι₁_cylinder]
    ext d x
    exact congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · obtain ⟨⟨x⟩, hx⟩ := x
    obtain ⟨m, rfl⟩ := ComposableArrows.mk₀_surjective x
    have h : ∀ {G : Assoc ⥤ Assoc} (α : addPoint ⟶ G),
        natTransComponent ((activeSubcategory (assProj.{u} ≫ 𝟙 _)).ι ▷ Δ[1] ≫ cylinder α)
          ⟨⟨ComposableArrows.mk₀ m⟩, hx⟩ = ULift.up (ComposableArrows.mk₁ (α.app m)) := fun α =>
      natTransComponent_cylinder α m
    have hr : ∀ {k l : Assoc} (f : k ⟶ l), inert (Ass.toFinPointed.map f) →
        IsInertOver (assProj.{u} ≫ 𝟙 _) (ULift.up (ComposableArrows.mk₁ f)) := fun f hf =>
      ⟨hf, isCocartesianEdge_uliftFunctor_nerveMap Ass.toFinPointed f (isCoCartesian_of_inert f hf)⟩
    refine ⟨m, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
    · exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
    · rw [h]
      exact hr _ (inert_collapseLeft m)
    · rw [h]
      exact hr _ (inert_collapseRight m)
    · rw [h]
      exact congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    · rw [h]
      exact congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Composites of active maps are active. -/
theorem isActive_comp {a b c : FinPointed} {f : a ⟶ b} {g : b ⟶ c} (hf : IsActive f)
    (hg : IsActive g) : IsActive (f ≫ g) := fun i hi => hf i (hg _ hi)

/-- All maps in a composable pair of active maps, followed by an identity, are active. -/
theorem isActive_map_mk₃ {a b c : FinPointed} {f : a ⟶ b} {g : b ⟶ c} (hf : IsActive f)
    (hg : IsActive g) {i j : Fin 4} (h : i ⟶ j) :
    IsActive ((ComposableArrows.mk₃ f g (𝟙 c)).map h) := by
  have h₁ : ∀ (i : Fin 4) (h : i ⟶ 3), IsActive ((ComposableArrows.mk₃ f g (𝟙 c)).map h) := by
    intro i h
    fin_cases i
    · exact isActive_comp hf (isActive_comp hg fun _ => id)
    · exact isActive_comp hg fun _ => id
    · exact fun _ => id
    · exact fun _ => id
  intro x hx
  refine h₁ i (homOfLE (Fin.le_last i)) x ?_
  have h₂ := congrArg (fun t => t.hom.toFun x) ((ComposableArrows.mk₃ f g (𝟙 c)).map_comp h
    (homOfLE (Fin.le_last j)))
  exact h₂.trans ((congrArg ((ComposableArrows.mk₃ f g (𝟙 c)).map
    (homOfLE (Fin.le_last j))).hom.toFun hx).trans (Pointed.Hom.map_point _))

/-- Two morphisms that agree after an identity are equal, also when this is read in arrows. -/
theorem eq_of_arrow_eq {D : Type*} [Category D] {y z : D} {h h' : y ⟶ z} {p q r : D} (f : p ⟶ q)
    (g : q ⟶ r) (h₁ : Arrow.mk f = Arrow.mk h) (h₂ : Arrow.mk g = Arrow.mk (𝟙 z))
    (h₃ : Arrow.mk (f ≫ g) = Arrow.mk h') : h = h' := by
  obtain ⟨rfl, rfl, e₁⟩ := (Arrow.mk_eq_mk_iff _ _).1 h₁
  obtain ⟨_, rfl, e₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 h₂
  have e₃ := Arrow.mk_inj _ _ |>.1 h₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e₁ e₂
  rw [← e₃, e₂, Category.comp_id, e₁]

/-- Two morphisms to `⟨1⟩` of the associative operad over the same active map are equal if they
agree after a weak operadic colimit. -/
theorem eq_of_isWeakOperadicColimit
    {k : rightCone (Δ[0] : SSet.{u}) ⟶ (activeSubcategory (assProj.{u} ≫ 𝟙 _) : SSet.{u})}
    (hk : IsWeakOperadicColimit (𝟙 _) assProj k) {x y : Assoc} (a : x ⟶ y)
    (ha : (activeSubcategory (assProj.{u} ≫ 𝟙 _)).ι.app _ (k.app _ coneEdge) =
      ULift.up (ComposableArrows.mk₁ a)) (h h' : y ⟶ (show Assoc from (1 : ℕ)))
    (hact : IsActive h.toFinPointed) (hP : h.toFinPointed = h'.toFinPointed)
    (hc : a ≫ h = a ≫ h') : h = h' := by
  let z : Assoc := (1 : ℕ)
  let P := Ass.toFinPointed
  let g : Fin 4 → assNerve.{u} _⦋2⦌ := ![ULift.up (ComposableArrows.mk₂ (a ≫ h) (𝟙 z)),
    ULift.up (ComposableArrows.mk₂ (a ≫ h) (𝟙 z)), ULift.up (ComposableArrows.mk₂ a h'),
    ULift.up (ComposableArrows.mk₂ a h)]
  let τ : finPointedNerve.{u} _⦋3⦌ :=
    ULift.up (ComposableArrows.mk₃ (P.map a) (P.map h) (𝟙 (P.obj z)))
  have hg : ∀ b c : Fin 3, b ≤ c → b.castSucc ≠ 0 → c.succ ≠ 0 →
      assNerve.{u}.δ b (g c.succ) = assNerve.δ c (g b.castSucc) := by
    intro b c hbc hb _
    fin_cases b
    · exact absurd rfl hb
    · fin_cases c
      · exact absurd hbc (by decide)
      · refine congrArg ULift.up ((nerve.δ₁_mk₂_eq a h').trans (Eq.trans ?_
          (nerve.δ₁_mk₂_eq (a ≫ h) (𝟙 z)).symm))
        rw [Category.comp_id, hc]
      · exact congrArg ULift.up ((nerve.δ₁_mk₂_eq a h).trans (nerve.δ₂_mk₂_eq (a ≫ h) (𝟙 z)).symm)
    · fin_cases c
      · exact absurd hbc (by decide)
      · exact absurd hbc (by decide)
      · exact congrArg ULift.up ((nerve.δ₂_mk₂_eq a h).trans (nerve.δ₂_mk₂_eq a h').symm)
  have hτ : ∀ j, j ≠ 0 → finPointedNerve.{u}.δ j τ = assProj.app _ (g j) := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact congrArg ULift.up (ComposableArrows.ext₂ rfl rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    · refine congrArg ULift.up (ComposableArrows.ext₂ rfl rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
        (Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm))
      exact (Category.comp_id _).trans hP
    · exact congrArg ULift.up (ComposableArrows.ext₂ rfl rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hfirst : InfinityCat.firstEdge (g 3) = ULift.up (ComposableArrows.mk₁ a) :=
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hactive : ∀ t : (Δ[3] : SSet.{u}) _⦋1⦌,
      IsActiveOver (𝟙 finPointedNerve.{u}) ((SSet.yonedaEquiv.symm τ).app _ t) := by
    have h₁ : IsActive (P.map a) := by
      have h₂ := isActiveOver_of_activeSubcategory (k.app _ coneEdge)
      rwa [ha] at h₂
    exact fun t => isActive_map_mk₃ h₁ hact
      (homOfLE ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))))
  obtain ⟨⟨s⟩, hs, -⟩ := InfinityCat.exists_simplex_of_lift assProj.{u} 0 g hg τ hτ
    fun σ₀ h₀ w => (isWeakOperadicColimit_iff (𝟙 _) assProj k).1 hk 1 σ₀ _ (by decide)
      (((InfinityCat.app_hornInitialEdge σ₀ (g 3) (h₀ 3 _)).trans hfirst).trans ha.symm) hactive
      (fun i => by
        fin_cases i
        · exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
        · exact congrArg ULift.up (ComposableArrows.ext₀ rfl)) w
  change ComposableArrows Assoc 3 at s
  have h₃ := congrArg (fun F : assNerve.{u} _⦋2⦌ =>
    Arrow.mk ((show ComposableArrows Assoc 2 from F.down).map' 1 2)) (hs 3 (by decide))
  have h₂ := congrArg (fun F : assNerve.{u} _⦋2⦌ =>
    Arrow.mk ((show ComposableArrows Assoc 2 from F.down).map' 1 2)) (hs 2 (by decide))
  have h₁ := congrArg (fun F : assNerve.{u} _⦋2⦌ =>
    Arrow.mk ((show ComposableArrows Assoc 2 from F.down).map' 1 2)) (hs 1 (by decide))
  refine eq_of_arrow_eq (s.map' 1 2) (s.map' 2 3) h₃ h₁ (Eq.trans ?_ h₂)
  exact congrArg Arrow.mk (s.map_comp _ _).symm

/-- Two morphisms of the associative operad from `⟨1⟩` over the same pointed map are equal. -/
theorem eq_of_toFinPointed_eq {n : ℕ} {f g : Ass.Hom 1 n} (h : f.toFinPointed = g.toFinPointed) :
    f = g := by
  refine Ass.Hom.ext h (funext fun j => ?_)
  have hp : (f.fibre j).Perm (g.fibre j) :=
    (List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 fun i => by
      rw [f.mem_fibre, g.mem_fibre, h]
  exact List.ext_getElem hp.length_eq fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The product of two letters in one of their two orders. -/
def product (l : List (Fin 2)) (h₁ : l.Nodup) (h₂ : ∀ i, i ∈ l) : Ass.Hom 2 1 where
  toFinPointed := fold 2
  fibre _ := l
  nodup _ := h₁
  mem_fibre i _ := ⟨fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _), fun _ => h₂ i⟩

/-- **The associative operad has no unit object over pointed sets.** No edge from an object over
`⟨0⟩` to an object over `⟨1⟩` is an operadic colimit: with one letter more, the two products of two
letters have the same restriction. -/
theorem not_isOperadicColimitDiagram_assProj
    (k : rightCone (Δ[0] : SSet.{u}) ⟶ (activeSubcategory (assProj.{u} ≫ 𝟙 _) : SSet.{u}))
    (h₀ : assProj.app _ ((activeSubcategory (assProj.{u} ≫ 𝟙 _)).ι.app _
      (k.app _ (SSet.yonedaEquiv (coneIncl Δ[0])))) = finStarVertex 0)
    (h₁ : assProj.app _ ((activeSubcategory (assProj.{u} ≫ 𝟙 _)).ι.app _
      (k.app _ (SSet.yonedaEquiv (conePt Δ[0])))) = finStarVertex 1) :
    ¬ IsOperadicColimitDiagram (𝟙 _) assProj k := by
  intro H
  obtain ⟨T, hT, hc⟩ := exists_isConcatWith.{u}
  have hw := H _ T hc
  rw [← δ_one_coneEdge] at h₀
  rw [← δ_zero_coneEdge] at h₁
  rw [δ_naturality_apply, δ_naturality_apply] at h₀ h₁
  obtain ⟨⟨e⟩, he⟩ : ∃ e, (activeSubcategory (assProj.{u} ≫ 𝟙 _)).ι.app _ (k.app _ coneEdge) = e :=
    ⟨_, rfl⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [he] at h₀ h₁
  obtain rfl : x = (0 : ℕ) := congrArg (fun z => z.down.obj 0) h₀
  obtain rfl : y = (1 : ℕ) := congrArg (fun z => z.down.obj 0) h₁
  have h₂ := eq_of_isWeakOperadicColimit hw (addPoint.map f) (by
    have h₃ := congrArg (fun t => t.app _ (k.app _ coneEdge)) hT
    refine h₃.trans ((congrArg ((uliftFunctor.map (nerveMap addPoint)).app _) he).trans
      (congrArg ULift.up ?_))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (product [0, 1] (by decide) (by decide)) (product [1, 0] (by decide) (by decide))
    (fun i hi => by
      cases i with
      | none => rfl
      | some i => exact absurd hi nofun) rfl (eq_of_toFinPointed_eq rfl)
  exact absurd (congrFun (congrArg Ass.Hom.fibre h₂) (0 : Fin 1)) (by decide)

end ComplementaryLemmas.UnitObject
