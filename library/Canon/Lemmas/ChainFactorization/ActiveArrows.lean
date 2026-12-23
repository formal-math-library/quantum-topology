import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.InfinityCat.OperadAlgebra

/-!
# Active arrows of pointed finite sets

The objects of the symmetric monoidal envelope of an ∞-operad are its objects with an active arrow
of pointed finite sets out of them (Lurie, *Higher algebra*, 2.2.4.1).  Over the targets of these
arrows a morphism of active arrows is coCartesian if its map of sources is inert, and such morphisms
exist: a map factors as an inert map followed by an active one.

## Main definitions and results

* `ChainFactorization.ActiveArrow`: the category of active arrows, with `source` and `target`.
* `ChainFactorization.ActiveArrow.isCoCartesianEdge_iff_isInert`,
  `ChainFactorization.ActiveArrow.exists_hom_of_target`: its coCartesian morphisms.
* `ChainFactorization.ActiveArrow.fromIdentity`: every active arrow receives the identity of its
  source.
-/

universe u

open CategoryTheory InfinityCat Simplicial

noncomputable section

namespace ChainFactorization

/-- The category of active arrows of pointed finite sets, which send no point to the base point
other than the base point. -/
abbrev ActiveArrow : Type u :=
  ObjectProperty.FullSubcategory fun f : Arrow FinPtd.{u} => ∀ i, f.hom i ≠ none

namespace ActiveArrow

/-- The source of an active arrow. -/
def source : ActiveArrow.{u} ⥤ FinPtd.{u} :=
  ObjectProperty.ι _ ⋙ Arrow.leftFunc

/-- The target of an active arrow. -/
def target : ActiveArrow.{u} ⥤ FinPtd.{u} :=
  ObjectProperty.ι _ ⋙ Arrow.rightFunc

/-- The active arrows, from their sources to their targets. -/
def arrow : source.{u} ⟶ target :=
  Functor.whiskerLeft (ObjectProperty.ι _) Arrow.leftToRight

/-- An active arrow sends no point to the base point. -/
theorem arrow_app_ne_none (f : ActiveArrow.{u}) (i : Fin (source.obj f).card) :
    arrow.app f i ≠ none :=
  f.property i

/-- A morphism of active arrows from its maps of sources and of targets. -/
def homMk {f g : ActiveArrow.{u}} (l : source.obj f ⟶ source.obj g)
    (r : target.obj f ⟶ target.obj g) (h : l ≫ arrow.app g = arrow.app f ≫ r) : f ⟶ g :=
  ObjectProperty.homMk (Arrow.homMk l r h)

/-- Morphisms of active arrows with the same maps of sources and of targets are equal. -/
theorem hom_ext {f g : ActiveArrow.{u}} {φ ψ : f ⟶ g} (hl : source.map φ = source.map ψ)
    (hr : target.map φ = target.map ψ) : φ = ψ :=
  ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ hl hr)

/-- The identities among the active arrows. -/
def identity : FinPtd.{u} ⥤ ActiveArrow.{u} where
  obj a := ⟨Arrow.mk (𝟙 a), fun _ => Option.some_ne_none _⟩
  map f := homMk f f ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- The morphism to an active arrow from the identity of its source. -/
def fromIdentity : source.{u} ⋙ identity ⟶ 𝟭 ActiveArrow.{u} where
  app f := homMk (𝟙 _) (arrow.app f) rfl
  naturality _ _ φ := hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (arrow.naturality φ)

/-- A morphism of active arrows is coCartesian over the targets if its map of sources is inert. -/
theorem isCoCartesianEdge_of_isInert {f g : ActiveArrow.{u}} (φ : f ⟶ g)
    (h : FinPtd.IsInert (source.map φ)) :
    IsCoCartesianEdge (nerveMap target.{u}) (ComposableArrows.mk₁ φ) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff target φ).2 fun z k w hw => ?_
  have hsq : source.map k ≫ arrow.app z = source.map φ ≫ arrow.app g ≫ w := by
    rw [arrow.naturality, ← hw, arrow.naturality_assoc]
  have hnone : ∀ i, source.map φ i = none → source.map k i = none := fun i hi => by
    by_contra hk
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hk
    refine arrow_app_ne_none z c ?_
    have h' := congrFun hsq i
    change (source.map k i).bind (arrow.app z) = (source.map φ i).bind (arrow.app g ≫ w) at h'
    rwa [hi, hc] at h'
  choose s hs hs' using h
  have hφ : ∀ {b : FinPtd.{u}} (m : source.obj g ⟶ b) j, (source.map φ ≫ m) (s j) = m j :=
    fun m j => congrArg (Option.bind · m) (hs j)
  let l : source.obj g ⟶ source.obj z := fun j => source.map k (s j)
  have hl : source.map φ ≫ l = source.map k := funext fun i => by
    change (source.map φ i).bind l = _
    cases hi : source.map φ i with
    | none => exact (hnone i hi).symm
    | some j => exact congrArg (source.map k) (hs' j i hi).symm
  refine ⟨homMk l w (funext fun j => ?_), ⟨rfl, hom_ext hl hw⟩, fun m hm =>
    hom_ext (funext fun j => ?_) hm.1⟩
  · rw [← hφ (l ≫ arrow.app z), ← hφ (arrow.app g ≫ w), ← hsq, ← Category.assoc, hl]
  · change source.map m j = l j
    rw [← hφ (source.map m), ← Functor.map_comp, hm.2]

/-- A map of pointed finite sets is an inert map followed by an active one. -/
theorem exists_inert_comp_active {a c : FinPtd.{u}} (m : a ⟶ c) :
    ∃ (b : FinPtd.{u}) (l : a ⟶ b) (n : b ⟶ c), FinPtd.IsInert l ∧ (∀ j, n j ≠ none) ∧
      l ≫ n = m := by
  let S := {i : Fin a.card // m i ≠ none}
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let l : a ⟶ FinPtd.of.{u} (Fintype.card S) :=
    fun i => if h : m i ≠ none then some (e ⟨i, h⟩) else none
  have hl : ∀ i j, l i = some j ↔ i = (e.symm j).1 := fun i j => by
    simp only [l]
    split
    · next h => rw [Option.some_inj, ← Equiv.eq_symm_apply, Subtype.ext_iff]
    · next h => exact iff_of_false (Option.some_ne_none j).symm fun h' => h (h' ▸ (e.symm j).2)
  refine ⟨_, l, fun j => m (e.symm j).1, fun j => ⟨(e.symm j).1, (hl _ j).2 rfl,
    fun i hi => (hl i j).1 hi⟩, fun j => (e.symm j).2, funext fun i => ?_⟩
  change (l i).bind _ = m i
  cases hi : l i with
  | some j => exact congrArg m ((hl i j).1 hi).symm
  | none =>
    by_contra hm
    have h' : l i = some (e ⟨i, fun h => hm h.symm⟩) := dif_pos _
    exact Option.some_ne_none _ (h'.symm.trans hi)

/-- A map out of the target of an active arrow is that of the targets of a morphism of active
arrows whose map of sources is inert. -/
theorem exists_hom_of_target (f : ActiveArrow.{u}) {c : FinPtd.{u}} (r : target.obj f ⟶ c) :
    ∃ (b : FinPtd.{u}) (n : b ⟶ c) (hn : ∀ j, n j ≠ none)
      (φ : f ⟶ (⟨Arrow.mk n, hn⟩ : ActiveArrow.{u})),
      FinPtd.IsInert (source.map φ) ∧ target.map φ = r := by
  obtain ⟨b, l, n, hl, hn, h⟩ := exists_inert_comp_active (arrow.app f ≫ r)
  exact ⟨b, n, hn, homMk l r h, hl, rfl⟩

/-- **The coCartesian morphisms of active arrows** over the targets are those whose map of sources
is inert. -/
theorem isCoCartesianEdge_iff_isInert {f g : ActiveArrow.{u}} (φ : f ⟶ g) :
    IsCoCartesianEdge (nerveMap target.{u}) (ComposableArrows.mk₁ φ) ↔
      FinPtd.IsInert (source.map φ) := by
  refine ⟨fun h => ?_, isCoCartesianEdge_of_isInert φ⟩
  obtain ⟨b, n, hn, ψ, hψ, hr⟩ := exists_hom_of_target f (target.map φ)
  have h' := isCoCartesianEdge_of_isInert ψ hψ
  rw [isCoCartesianEdge_nerveMap_mk₁_iff] at h h'
  obtain ⟨k, ⟨hk, hφk⟩, -⟩ := h ψ (𝟙 _) ((Category.comp_id _).trans hr.symm)
  obtain ⟨k', ⟨hk', hψk'⟩, -⟩ := h' φ (𝟙 _) ((Category.comp_id _).trans hr)
  have hkk' : k ≫ k' = 𝟙 g := (h φ (𝟙 _) (Category.comp_id _)).unique
    ⟨by rw [target.map_comp, hk, hk']; exact Category.comp_id _,
      by rw [← Category.assoc, hφk, hψk']⟩ ⟨target.map_id _, Category.comp_id _⟩
  have hk'k : k' ≫ k = 𝟙 _ := (h' ψ (𝟙 _) (Category.comp_id _)).unique
    ⟨by rw [target.map_comp, hk, hk']; exact Category.comp_id _,
      by rw [← Category.assoc, hψk', hφk]⟩ ⟨target.map_id _, Category.comp_id _⟩
  have hφ : ∀ i j, source.map φ i = some j ↔
      ∃ l, source.map ψ i = some l ∧ source.map k' l = some j :=
    fun i j => by rw [← Option.bind_eq_some_iff, ← hψk', source.map_comp]; rfl
  intro j
  obtain ⟨l, hl, hlj⟩ : ∃ l, source.map k j = some l ∧ source.map k' l = some j :=
    Option.bind_eq_some_iff.1 (congrFun (congrArg source.map hkk') j)
  obtain ⟨i, hi, hi'⟩ := hψ l
  refine ⟨i, (hφ i j).2 ⟨l, hi, hlj⟩, fun i' h' => hi' i' ?_⟩
  obtain ⟨l', hl', hlj'⟩ := (hφ i' j).1 h'
  obtain ⟨j', hj', e⟩ : ∃ j', source.map k' l' = some j' ∧ source.map k j' = some l' :=
    Option.bind_eq_some_iff.1 (congrFun (congrArg source.map hk'k) l')
  obtain rfl : j = j' := Option.some.inj (hlj'.symm.trans hj')
  exact hl'.trans (e.symm.trans hl)

end ActiveArrow

end ChainFactorization

end
