/-
Orders on the edges of the cube that agree around the squares.
-/
import Canon.Lemmas.Burnside.CubeLaxIso
import Canon.Lemmas.Burnside.SameOrder

/-!
# Orders on the edges of the cube

Let `F` be a functor from the cube category to the Burnside category and give, for every edge, a
collection of one-dimensional boxes. If around every square the two composites order the fibres
in the same way, the collections extend to all morphisms compatibly with the composition, and
`F` has a one-dimensional spatial refinement.

## Main definitions

* `Burnside.Cube.extendOrder e₁ u v f`: the extension to a morphism, along a chain of edges.

## Main results

* `Burnside.Cube.nonempty_spatialRefinement_one_of_edges`: the refinement.
-/

universe ℓ

open CategoryTheory BoxMap BoxMap.Config

namespace Burnside

namespace Cube

variable {n : ℕ}

/-- No vertex lies strictly between the ends of an edge below another edge. -/
theorem IsEdge.eq_of_le {u m v : Cube n} (h : IsEdge u v) (h' : IsEdge u m)
    (hm : ∀ i, v.vertex i ≤ m.vertex i) : m = v := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨m⟩ := m
  obtain ⟨v⟩ := v
  obtain ⟨a, ha, hu⟩ := h'
  replace ha : m a = false := ha
  replace hc : v c = false := hc
  replace hu : Function.update v c true = Function.update m a true := congrArg Cube.vertex hu
  replace hm : ∀ i, v i ≤ m i := hm
  have hca : a = c := by
    by_contra hne
    have h1 := congrFun hu a
    rw [Function.update_of_ne hne, Function.update_self] at h1
    have h2 := hm a
    rw [h1, ha] at h2
    exact absurd h2 (by decide)
  subst hca
  refine congrArg Cube.mk (funext fun i => ?_)
  by_cases hi : i = a
  · subst hi
    exact ha.trans hc.symm
  · have := congrFun hu i
    rwa [Function.update_of_ne hi, Function.update_of_ne hi, eq_comm] at this

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{ℓ}}
  (e₁ : ∀ ⦃u v : Cube n⦄ (f : u ⟶ v), IsEdge u v → Config 1 (F.map f.toLoc).source)

local instance wellFoundedRelationVertex : WellFoundedRelation (Cube n) :=
  ⟨fun m u => m.vertex < u.vertex, InvImage.wf Cube.vertex wellFounded_lt⟩

open scoped Classical in
/-- The extension of collections on the edges to all morphisms: on an edge the given one, on an
identity the full boxes, on another morphism the composite of a first edge and the extension to
the rest. -/
noncomputable def extendOrder (u v : Cube n) (f : u ⟶ v) : Config 1 (F.map f.toLoc).source :=
  if hf : IsEdge u v then e₁ f hf
  else if h : u = v then Config.unit 1 _ (by
    subst h
    obtain rfl : f = 𝟙 u := Subsingleton.elim _ _
    exact fun a b hab => (mapId_source F u a).symm.trans
      ((congrArg (F.mapId ⟨u⟩).toEquiv hab).trans (mapId_source F u b)))
  else
    relabel (compHom F (Classical.choose_spec (exists_isEdge_of_ne f h)).1.hom
        ⟨⟨(Classical.choose_spec (exists_isEdge_of_ne f h)).2⟩⟩ f (Subsingleton.elim _ _))
      (boxComp (extendOrder (Classical.choose (exists_isEdge_of_ne f h)) v
          ⟨⟨(Classical.choose_spec (exists_isEdge_of_ne f h)).2⟩⟩)
        (e₁ (Classical.choose_spec (exists_isEdge_of_ne f h)).1.hom
          (Classical.choose_spec (exists_isEdge_of_ne f h)).1))
termination_by u
decreasing_by exact (Classical.choose_spec (exists_isEdge_of_ne f h)).1.lt

theorem extendOrder_edge {u v : Cube n} (f : u ⟶ v) (hf : IsEdge u v) :
    extendOrder e₁ u v f = e₁ f hf := by
  rw [extendOrder, dif_pos hf]

theorem extendOrder_of_not_edge {u v : Cube n} (f : u ⟶ v) (hf : ¬ IsEdge u v) (h : u ≠ v) :
    ∃ (m : Cube n) (e : u ⟶ m) (he : IsEdge u m) (f' : m ⟶ v) (hc : e ≫ f' = f), m ≠ v ∧
      extendOrder e₁ u v f = relabel (compHom F e f' f hc)
        (boxComp (extendOrder e₁ m v f') (e₁ e he)) := by
  rw [extendOrder, dif_neg hf, dif_neg h]
  exact ⟨_, _, _, _, _, fun hm => hf
    (hm ▸ (Classical.choose_spec (exists_isEdge_of_ne f h)).1), rfl⟩

variable (hψ : ∀ ⦃u m m' w : Cube n⦄ (f₁ : u ⟶ m) (f₂ : m ⟶ w) (g₁ : u ⟶ m') (g₂ : m' ⟶ w)
    (hf₁ : IsEdge u m) (hf₂ : IsEdge m w) (hg₁ : IsEdge u m') (hg₂ : IsEdge m' w), m ≠ m' →
    ∀ (d : u ⟶ w) (hf : f₁ ≫ f₂ = d) (hg : g₁ ≫ g₂ = d),
      SameOrder (relabel (compHom F f₁ f₂ d hf) (boxComp (e₁ f₂ hf₂) (e₁ f₁ hf₁)))
        (relabel (compHom F g₁ g₂ d hg) (boxComp (e₁ g₂ hg₂) (e₁ g₁ hg₁))))

include hψ

/-- The extension has, on a morphism, the order of the composite of any first edge and the
extension on the rest. -/
theorem sameOrder_extendOrder_of_isEdge (u : Cube n) : ∀ {m v : Cube n} (f : u ⟶ v) (g : u ⟶ m)
    (hg : IsEdge u m) (h : m ⟶ v) (hc : g ≫ h = f), m ≠ v →
    SameOrder (extendOrder e₁ u v f)
      (relabel (compHom F g h f hc) (boxComp (extendOrder e₁ m v h) (e₁ g hg))) := by
  induction u using induction_vertex with
  | h u ih =>
    intro m v f g hg h hc hmv
    have hne : u ≠ v := by
      rintro rfl
      exact absurd (lt_of_lt_of_le hg.lt h.down.down) (lt_irrefl _)
    have hnE : ¬ IsEdge u v := fun hE => hmv (hE.eq_of_le hg h.down.down)
    obtain ⟨m₀, e, he, f', hc', hm₀v, hext⟩ := extendOrder_of_not_edge e₁ f hnE hne
    rw [hext]
    by_cases hm : m₀ = m
    · subst hm
      obtain rfl : e = g := Subsingleton.elim _ _
      obtain rfl : f' = h := Subsingleton.elim _ _
      exact SameOrder.refl _
    · obtain ⟨w, hw₀, hw, hwv⟩ := exists_isEdge_isEdge he hg hm f'.down.down h.down.down
      by_cases hwv' : w = v
      · subst hwv'
        rw [extendOrder_edge e₁ f' hw₀, extendOrder_edge e₁ h hw]
        exact hψ e f' g h he hw₀ hg hw hm f hc' hc
      · have h' : w ⟶ v := ⟨⟨hwv⟩⟩
        have k₀ := (ih m₀ he.lt f' hw₀.hom hw₀ h' (Subsingleton.elim _ _) hwv').boxComp
          (SameOrder.refl (e₁ e he))
        have k := (ih m hg.lt h hw.hom hw h' (Subsingleton.elim _ _) hwv').boxComp
          (SameOrder.refl (e₁ g hg))
        refine (k₀.relabel _).trans (SameOrder.trans ?_ (k.relabel _).symm)
        rw [← relabel_compHom_assoc F e hw₀.hom h' (fg := e ≫ hw₀.hom) rfl
            (Subsingleton.elim _ _) (Subsingleton.elim _ _) hc',
          ← relabel_compHom_assoc F g hw.hom h' (fg := e ≫ hw₀.hom)
            (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) hc]
        exact ((SameOrder.refl _).boxComp
          (hψ e hw₀.hom g hw.hom he hw₀ hg hw hm _ rfl (Subsingleton.elim _ _))).relabel _

/-- The extension is compatible with composition. -/
theorem sameOrder_extendOrder_comp (u : Cube n) : ∀ {m v : Cube n} (g : u ⟶ m) (h : m ⟶ v)
    (f : u ⟶ v) (hc : g ≫ h = f), u ≠ m → m ≠ v →
    SameOrder (relabel (compHom F g h f hc)
        (boxComp (extendOrder e₁ m v h) (extendOrder e₁ u m g)))
      (extendOrder e₁ u v f) := by
  induction u using induction_vertex with
  | h u ih =>
    intro m v g h f hc hum hmv
    by_cases hE : IsEdge u m
    · rw [extendOrder_edge e₁ g hE]
      exact (sameOrder_extendOrder_of_isEdge e₁ hψ u f g hE h hc hmv).symm
    · obtain ⟨m₁, e, he, g', hc₁, hm₁, hext⟩ := extendOrder_of_not_edge e₁ g hE hum
      have hm₁v : m₁ ≠ v := by
        rintro rfl
        exact hm₁ (congrArg Cube.mk (funext fun i =>
          le_antisymm (h.down.down i) (g'.down.down i)))
      have k := ((ih m₁ he.lt g' h (g' ≫ h) rfl hm₁ hmv).boxComp
        (SameOrder.refl (e₁ e he))).relabel (compHom F e (g' ≫ h) f (Subsingleton.elim _ _))
      rw [hext, relabel_compHom_assoc F e g' h hc₁ rfl hc (Subsingleton.elim _ _)]
      exact k.trans (sameOrder_extendOrder_of_isEdge e₁ hψ u f e he (g' ≫ h)
        (Subsingleton.elim _ _) hm₁v).symm

/-- **One-dimensional refinements on the cube.** Collections on the edges whose composites have
the same order around every square give a one-dimensional spatial refinement. -/
theorem nonempty_spatialRefinement_one_of_edges : Nonempty (SpatialRefinement F 1) := by
  refine nonempty_spatialRefinement_one_of_sameOrder (chainLengthLE_cube n)
    (c := fun u v f => extendOrder e₁ u v f) fun u m v f g fg h hf hg => ?_
  refine sameOrder_extendOrder_comp e₁ hψ u f g fg h ?_ ?_
  · exact fun he => hf he (Subsingleton.elim _ _)
  · exact fun he => hg he (Subsingleton.elim _ _)

end Cube

end Burnside
