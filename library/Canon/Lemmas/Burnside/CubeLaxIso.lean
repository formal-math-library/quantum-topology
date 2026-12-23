/-
A lax 2-functor from the cube to the Burnside category is determined by its values on the
vertices, the edges and the two-dimensional faces.
-/
import Canon.Lemmas.Burnside.IsoOver
import Canon.Burnside.Cube
import Mathlib.Order.WellFounded
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Pi

/-!
# Functors on the cube are determined by vertices, edges and faces

Let `F` and `F'` be strictly unitary lax 2-functors from the cube category `2^n` to the
Burnside category. Suppose given bijections `φ` between their sets at the vertices and
bijections `ψ` over `φ` between their correspondences along the edges of the cube, such that
around every square of edges the two composites of the bijections `ψ` agree. Then `φ` and `ψ`
extend to an isomorphism from `F` to `F'`. This is the uniqueness part of Lemma 4.5 of Lawson,
Lipshitz and Sarkar, *Khovanov homotopy type, Burnside category and products*.

The extension on a morphism is defined along a chain of edges: it is the composite of the
bijection of a first edge and of the extension on the rest of the morphism. It does not depend
on the first edge, because two first edges span a square, and so it respects the composition
of all morphisms.

## Main definitions

* `Burnside.Cube.IsEdge u v`: the vertices `u` and `v` span an edge, with `u` above `v`.
* `Burnside.Cube.extendEdges ψ u v f`: the extension of the bijections `ψ` to the morphism `f`.

## Main results

* `Burnside.Cube.extendEdges_comp`: the extension respects the composition.
* `Burnside.Cube.exists_laxIso_of_faces`: the isomorphism from `F` to `F'`.
-/

universe ℓ

open CategoryTheory

namespace Burnside

namespace Cube

variable {n : ℕ}

/-- The vertices `u` and `v` span an edge of the cube with `u` above `v`: the vertex `u` is
obtained from `v` by changing one coordinate from `0` to `1`. -/
def IsEdge (u v : Cube n) : Prop :=
  ∃ c, v.vertex c = false ∧ u = ⟨Function.update v.vertex c true⟩

/-- The morphism of the cube category along an edge. -/
def IsEdge.hom {u v : Cube n} (h : IsEdge u v) : u ⟶ v :=
  ⟨⟨fun i => by
    obtain ⟨c, hc, rfl⟩ := h
    by_cases hi : i = c
    · subst hi
      rw [hc]
      exact Bool.false_le _
    · exact (Function.update_of_ne hi true v.vertex).symm ▸ le_rfl⟩⟩

/-- The lower vertex of an edge is strictly smaller than the upper vertex. -/
theorem IsEdge.lt {u v : Cube n} (h : IsEdge u v) : v.vertex < u.vertex := by
  refine lt_of_le_of_ne h.hom.down.down fun he => ?_
  obtain ⟨c, hc, rfl⟩ := h
  have h1 := congrFun he c
  rw [hc] at h1
  simp at h1

/-- Two morphisms of the cube category with the same source and the same target are equal. -/
instance instSubsingletonHom (u v : Cube n) : Subsingleton (u ⟶ v) :=
  inferInstanceAs (Subsingleton (ULift (PLift (∀ i, v.vertex i ≤ u.vertex i))))

/-- A morphism of the cube category between two different vertices begins with an edge. -/
theorem exists_isEdge_of_ne {u v : Cube n} (f : u ⟶ v) (h : u ≠ v) :
    ∃ m : Cube n, IsEdge u m ∧ ∀ i, v.vertex i ≤ m.vertex i := by
  obtain ⟨u⟩ := u
  obtain ⟨v⟩ := v
  have hle : ∀ i, v i ≤ u i := f.down.down
  have hne : ∃ c, u c ≠ v c := by
    by_contra hcon
    exact h (congrArg Cube.mk (funext fun i => by
      by_contra hi
      exact hcon ⟨i, hi⟩))
  obtain ⟨c, hc⟩ := hne
  have huc : u c = true := by
    have := hle c
    revert this hc
    cases u c <;> cases v c <;> simp
  have hvc : v c = false := by
    rw [huc] at hc
    revert hc
    cases v c <;> simp
  refine ⟨⟨Function.update u c false⟩, ⟨c, Function.update_self c false u, ?_⟩, fun i => ?_⟩
  · refine congrArg Cube.mk ?_
    change u = Function.update (Function.update u c false) c true
    rw [Function.update_idem]
    exact (Function.update_eq_self_iff.2 huc.symm).symm
  · change v i ≤ Function.update u c false i
    by_cases hi : i = c
    · subst hi
      rw [hvc]
      exact Bool.false_le _
    · rw [Function.update_of_ne hi]
      exact hle i

/-- Two different edges out of a vertex that both lie above a vertex `v` are two sides of a
square of edges whose fourth vertex lies above `v`. -/
theorem exists_isEdge_isEdge {u m m' v : Cube n} (h₁ : IsEdge u m) (h₂ : IsEdge u m')
    (hne : m ≠ m') (hm : ∀ i, v.vertex i ≤ m.vertex i) (hm' : ∀ i, v.vertex i ≤ m'.vertex i) :
    ∃ w : Cube n, IsEdge m w ∧ IsEdge m' w ∧ ∀ i, v.vertex i ≤ w.vertex i := by
  obtain ⟨m⟩ := m
  obtain ⟨m'⟩ := m'
  obtain ⟨v⟩ := v
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, hb, hu⟩ := h₂
  have hu' : Function.update m a true = Function.update m' b true := congrArg Cube.vertex hu
  replace ha : m a = false := ha
  replace hb : m' b = false := hb
  replace hm : ∀ i, v i ≤ m i := hm
  replace hm' : ∀ i, v i ≤ m' i := hm'
  have hmm : ∀ i, i ≠ a → i ≠ b → m i = m' i := by
    intro i hia hib
    have := congrFun hu' i
    rwa [Function.update_of_ne hia, Function.update_of_ne hib] at this
  have hab : a ≠ b := by
    rintro rfl
    refine hne (congrArg Cube.mk (funext fun i => ?_))
    by_cases hi : i = a
    · subst hi
      exact ha.trans hb.symm
    · exact hmm i hi hi
  have hmb : m b = true := by
    have := congrFun hu' b
    rwa [Function.update_of_ne (Ne.symm hab), Function.update_self] at this
  have hma : m' a = true := by
    have := congrFun hu' a
    rw [Function.update_self, Function.update_of_ne hab] at this
    exact this.symm
  refine ⟨⟨Function.update m b false⟩, ⟨b, Function.update_self b false m, ?_⟩,
    ⟨a, ?_, ?_⟩, fun i => ?_⟩
  · refine congrArg Cube.mk ?_
    change m = Function.update (Function.update m b false) b true
    rw [Function.update_idem]
    exact (Function.update_eq_self_iff.2 hmb.symm).symm
  · change Function.update m b false a = false
    rw [Function.update_of_ne hab]
    exact ha
  · refine congrArg Cube.mk (funext fun i => ?_)
    change m' i = Function.update (Function.update m b false) a true i
    by_cases hia : i = a
    · subst hia
      rw [Function.update_self]
      exact hma
    · rw [Function.update_of_ne hia]
      by_cases hib : i = b
      · subst hib
        rw [Function.update_self]
        exact hb
      · rw [Function.update_of_ne hib]
        exact (hmm i hia hib).symm
  · change v i ≤ Function.update m b false i
    by_cases hib : i = b
    · subst hib
      have := hm' i
      rw [hb] at this
      exact this.trans (Bool.false_le _)
    · rw [Function.update_of_ne hib]
      exact hm i

/-- Induction along the cube: a property holds for all vertices if it holds for a vertex as
soon as it holds for all vertices with smaller coordinates. -/
theorem induction_vertex {P : Cube n → Prop}
    (h : ∀ u : Cube n, (∀ m : Cube n, m.vertex < u.vertex → P m) → P u) (u : Cube n) : P u :=
  (InvImage.wf Cube.vertex wellFounded_lt).induction u h

section Extend

variable {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{ℓ}}
  {φ : ∀ v : Cube n, (F.obj ⟨v⟩).carrier ≃ (F'.obj ⟨v⟩).carrier}

/-- The bijection over `φ` between the correspondences of a morphism of the cube category
between two equal vertices, which is an identity morphism. -/
def isoOverOfEq (φ : ∀ v : Cube n, (F.obj ⟨v⟩).carrier ≃ (F'.obj ⟨v⟩).carrier) {u v : Cube n}
    (h : u = v) (f : u ⟶ v) : IsoOver F F' φ f := by
  subst h
  exact (Subsingleton.elim (𝟙 u) f) ▸ IsoOver.id φ u

variable (ψ : ∀ ⦃u v : Cube n⦄ (f : u ⟶ v), IsEdge u v → IsoOver F F' φ f)

/-- The relation on the vertices of the cube along which the extension is defined: a vertex is
smaller than another if its coordinates are at most those of the other, and not all equal. -/
local instance wellFoundedRelation : WellFoundedRelation (Cube n) :=
  ⟨fun m u => m.vertex < u.vertex, InvImage.wf Cube.vertex wellFounded_lt⟩

open scoped Classical in
/-- The extension of bijections `ψ` over `φ` on the edges of the cube to all morphisms of the
cube category: on an identity morphism it is the bijection that corresponds to `φ`, and on
another morphism it is the composite of the bijection of a first edge and of the extension on
the rest of the morphism. -/
noncomputable def extendEdges (u v : Cube n) (f : u ⟶ v) : IsoOver F F' φ f :=
  if h : u = v then isoOverOfEq φ h f
  else
    (ψ (Classical.choose_spec (exists_isEdge_of_ne f h)).1.hom
        (Classical.choose_spec (exists_isEdge_of_ne f h)).1).comp
      (extendEdges (Classical.choose (exists_isEdge_of_ne f h)) v
        ⟨⟨(Classical.choose_spec (exists_isEdge_of_ne f h)).2⟩⟩)
      (Subsingleton.elim _ _)
termination_by u
decreasing_by exact (Classical.choose_spec (exists_isEdge_of_ne f h)).1.lt

/-- The extension on an identity morphism is the bijection that corresponds to `φ`. -/
theorem extendEdges_id (u : Cube n) : extendEdges ψ u u (𝟙 u) = IsoOver.id φ u := by
  rw [extendEdges, dif_pos rfl]
  rfl

/-- The extension on a morphism between two different vertices is the composite of the
bijection of an edge and of the extension on the rest of the morphism. -/
theorem extendEdges_of_ne {u v : Cube n} (f : u ⟶ v) (h : u ≠ v) :
    ∃ (m : Cube n) (e : u ⟶ m) (he : IsEdge u m) (f' : m ⟶ v) (hc : e ≫ f' = f),
      extendEdges ψ u v f = (ψ e he).comp (extendEdges ψ m v f') hc := by
  rw [extendEdges, dif_neg h]
  exact ⟨_, _, _, _, _, rfl⟩

variable (hψ : ∀ ⦃u m m' w : Cube n⦄ (f₁ : u ⟶ m) (f₂ : m ⟶ w) (g₁ : u ⟶ m') (g₂ : m' ⟶ w)
    (hf₁ : IsEdge u m) (hf₂ : IsEdge m w) (hg₁ : IsEdge u m') (hg₂ : IsEdge m' w), m ≠ m' →
    ∀ (d : u ⟶ w) (hf : f₁ ≫ f₂ = d) (hg : g₁ ≫ g₂ = d),
      (ψ f₁ hf₁).comp (ψ f₂ hf₂) hf = (ψ g₁ hg₁).comp (ψ g₂ hg₂) hg)

include hψ

/-- If the bijections on the edges agree around every square, the extension on a morphism is
the composite of the bijection of any first edge and of the extension on the rest of the
morphism. -/
theorem extendEdges_eq_comp_of_isEdge (u : Cube n) : ∀ {m v : Cube n} (f : u ⟶ v) (g : u ⟶ m)
    (hg : IsEdge u m) (h : m ⟶ v) (hc : g ≫ h = f),
    extendEdges ψ u v f = (ψ g hg).comp (extendEdges ψ m v h) hc := by
  induction u using induction_vertex with
  | h u ih =>
    intro m v f g hg h hc
    have hne : u ≠ v := by
      rintro rfl
      exact absurd (lt_of_lt_of_le hg.lt h.down.down) (lt_irrefl _)
    obtain ⟨m₀, e, he, f', hc', hext⟩ := extendEdges_of_ne ψ f hne
    rw [hext]
    by_cases hm : m₀ = m
    · subst hm
      obtain rfl : e = g := Subsingleton.elim _ _
      obtain rfl : f' = h := Subsingleton.elim _ _
      rfl
    · obtain ⟨w, hw₀, hw, hwv⟩ := exists_isEdge_isEdge he hg hm f'.down.down h.down.down
      have h' : w ⟶ v := ⟨⟨hwv⟩⟩
      rw [ih m₀ he.lt f' hw₀.hom hw₀ h' (Subsingleton.elim _ _),
        ih m hg.lt h hw.hom hw h' (Subsingleton.elim _ _),
        ← IsoOver.comp_assoc (ψ e he) (ψ hw₀.hom hw₀) (extendEdges ψ w v h')
          (rfl : e ≫ hw₀.hom = e ≫ hw₀.hom) (Subsingleton.elim _ _) (Subsingleton.elim _ _) hc',
        ← IsoOver.comp_assoc (ψ g hg) (ψ hw.hom hw) (extendEdges ψ w v h')
          (Subsingleton.elim _ _ : g ≫ hw.hom = e ≫ hw₀.hom) (Subsingleton.elim _ _)
          (Subsingleton.elim _ _) hc,
        hψ e hw₀.hom g hw.hom he hw₀ hg hw hm (e ≫ hw₀.hom) rfl (Subsingleton.elim _ _)]

/-- If the bijections on the edges agree around every square, their extension is compatible
with the composition of morphisms of the cube category. -/
theorem extendEdges_comp (u : Cube n) : ∀ {m v : Cube n} (g : u ⟶ m) (h : m ⟶ v) (f : u ⟶ v)
    (hc : g ≫ h = f),
    extendEdges ψ u v f = (extendEdges ψ u m g).comp (extendEdges ψ m v h) hc := by
  induction u using induction_vertex with
  | h u ih =>
    intro m v g h f hc
    by_cases hum : u = m
    · subst hum
      obtain rfl : g = 𝟙 u := Subsingleton.elim _ _
      obtain rfl : f = h := Subsingleton.elim _ _
      rw [extendEdges_id]
      exact (IsoOver.id_comp _).symm
    · obtain ⟨m₁, e₁, he₁, g', hc₁, hext⟩ := extendEdges_of_ne ψ g hum
      rw [hext, extendEdges_eq_comp_of_isEdge ψ hψ u f e₁ he₁ (g' ≫ h) (Subsingleton.elim _ _),
        ih m₁ he₁.lt g' h (g' ≫ h) rfl]
      exact (IsoOver.comp_assoc _ _ _ _ _ _ _).symm

/-- If the bijections on the edges agree around every square, their extension has the given
bijection on every edge. -/
theorem extendEdges_of_isEdge {u v : Cube n} (f : u ⟶ v) (hf : IsEdge u v) :
    extendEdges ψ u v f = ψ f hf := by
  rw [extendEdges_eq_comp_of_isEdge ψ hψ u f f hf (𝟙 v) (Category.comp_id f), extendEdges_id]
  exact IsoOver.comp_id _

/-- **A functor on the cube is determined by its vertices, edges and faces.**  Let `F` and
`F'` be strictly unitary lax 2-functors from the cube category to the Burnside category, with
bijections `φ` between their sets at the vertices and bijections `ψ` over `φ` between their
correspondences along the edges.  If around every square of edges the two composites of the
bijections `ψ` agree, then there is an isomorphism from `F` to `F'` that is `φ` at the vertices
and `ψ` along the edges (the uniqueness part of Lemma 4.5 of Lawson, Lipshitz and Sarkar). -/
theorem exists_laxIso_of_faces : ∃ Ψ : LaxIso F F', (∀ v : Cube n, Ψ.obj v = φ v) ∧
    ∀ ⦃u v : Cube n⦄ (f : u ⟶ v) (hf : IsEdge u v), Ψ.map f = (ψ f hf).toEquiv :=
  ⟨LaxIso.ofIsoOver φ (fun u v f => extendEdges ψ u v f)
      (fun _ _ _ f g => extendEdges_comp ψ hψ _ f g (f ≫ g) rfl),
    fun _ => rfl, fun _ _ f hf => congrArg IsoOver.toEquiv (extendEdges_of_isEdge ψ hψ f hf)⟩

end Extend

end Cube

end Burnside
