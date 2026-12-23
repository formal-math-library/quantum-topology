import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
import Mathlib.Topology.Instances.ZMod

universe u

namespace BarEGFreeness

open CategoryTheory Limits MonoidalCategory TopCat Opposite SimplexCategory Simplicial

variable {G : Type u}

/-- The underlying set of `G`, with the indiscrete topology: every map into it is continuous. -/
def Label (G : Type u) : Type u := G

/-- The indiscrete topology on the labels. -/
instance (G : Type u) : TopologicalSpace (Label G) := ⊤

/-- An element of `G` read as a label. -/
def Label.mk (a : G) : Label G := a

/-- A label read as an element of `G`. -/
def Label.out (a : Label G) : G := a

/-- The indices of a point of a standard simplex at which its weight is positive. -/
noncomputable def posSupport {k : ℕ} (u : stdSimplex ℝ (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => 0 < u.1 i

/-- A point of a standard simplex has some vertex of positive weight. -/
lemma posSupport_nonempty {k : ℕ} (u : stdSimplex ℝ (Fin k)) : (posSupport u).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, posSupport, Finset.filter_eq_empty_iff] at h
  have h0 : ∀ i, u.1 i = 0 := fun i => le_antisymm (not_lt.1 (h (Finset.mem_univ i))) (u.2.1 i)
  have hs : ∑ i, u.1 i = 1 := stdSimplex.sum_eq_one u
  simp only [h0, Finset.sum_const_zero] at hs
  exact zero_ne_one hs

/-- The label of the first vertex of positive weight of a point of a labelled simplex. -/
noncomputable def firstOf {k : ℕ} (x : Fin k → G) (u : stdSimplex ℝ (Fin k)) : G :=
  x ((posSupport u).min' (posSupport_nonempty u))

/-- Pushing a point forward along a monotone map of vertices moves its first vertex of positive
weight along the map, so the first label respects the identifications `(θ^* x, u) ~ (x, θ_* u)`. -/
lemma firstOf_map {a b : ℕ} (f : Fin a → Fin b) (hf : Monotone f) (x : Fin b → G)
    (u : stdSimplex ℝ (Fin a)) : firstOf (x ∘ f) u = firstOf x (stdSimplex.map f u) := by
  classical
  have hS : posSupport (stdSimplex.map f u) = (posSupport u).image f := by
    ext m
    simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    change 0 < (FunOnFinite.linearMap ℝ ℝ f u.1) m ↔ _
    rw [FunOnFinite.linearMap_apply_apply,
      Finset.sum_pos_iff_of_nonneg (fun i _ => u.2.1 i)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hp⟩ => ⟨i, hp, hi⟩, fun ⟨i, hp, hi⟩ => ⟨i, hi, hp⟩⟩
  have key : ∀ (s t : Finset (Fin b)) (hs : s.Nonempty) (ht : t.Nonempty), s = t →
      s.min' hs = t.min' ht := by
    rintro s t hs ht rfl
    rfl
  unfold firstOf
  rw [key _ _ (posSupport_nonempty _) ((posSupport_nonempty u).image f) hS,
    Finset.min'_image hf]
  rfl

/-- The first vertex of a point of `|[n] ↦ Gⁿ⁺¹|`, as a map to `G` with the indiscrete
topology. -/
noncomputable def firstVertex [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (Action.barEG G).V ⟶ TopCat.of (Label G) :=
  coend.desc (F := (realizationBifunctor (𝟭 SimplexCategory)).obj
      (Action.homogeneousBar G (𝟙_ (Action TopCat.{u} G)) ⋙ Action.forget _ _))
    (fun n => TopCat.ofHom ⟨fun p => Label.mk (firstOf (k := n.len + 1) p.1.1 p.2.down),
      continuous_top⟩)
    (fun i j g => by
      ext p
      exact firstOf_map _ g.toOrderHom.monotone p.1.1 p.2.down)

/-- The first vertex is equivariant: translating a point by `g` multiplies its first vertex by
`g` on the left. -/
lemma firstVertex_ρ [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G)
    (p : (Action.barEG G).V) :
    Label.out (G := G) (firstVertex (TopCat.Hom.hom ((Action.barEG G).ρ g) p)) =
      g * Label.out (G := G) (firstVertex p) := by
  have h : (Action.barEG G).ρ g ≫ firstVertex =
      firstVertex ≫ TopCat.ofHom (X := Label G) (Y := Label G)
        ⟨fun a => Label.mk (g * Label.out a), continuous_top⟩ := by
    refine coend.hom_ext fun n => ?_
    erw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc]
    ext q
    rfl
  exact ConcreteCategory.congr_hom h p

end BarEGFreeness

open CategoryTheory BarEGFreeness in
/-- Every element `g ≠ 1` of a topological group moves every point of the bar model
`|[n] ↦ Gⁿ⁺¹|` of `EG` used by the homotopy fixed groupoid: the action is free.
Catalogue: qt-def-homotopy-fixed-groupoid-c-hg. -/
theorem barEG_free {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) (hg : g ≠ 1) (x : (Action.barEG G).V) :
    TopCat.Hom.hom ((Action.barEG G).ρ g) x ≠ x := by
  intro h
  have e := firstVertex_ρ g x
  rw [h] at e
  exact hg (mul_eq_right.1 e.symm)

open CategoryTheory Limits MonoidalCategory Opposite SimplexCategory Simplicial in
/-- The bar model of `EG` for the group of order two is not a single point (nor empty).
Catalogue: qt-def-homotopy-fixed-groupoid-c-hg. -/
theorem not_subsingleton_barEG_zmod_two :
    ¬ Subsingleton (Action.barEG (Multiplicative (ZMod 2))).V := by
  intro hs
  let G := Multiplicative (ZMod 2)
  let F := (realizationBifunctor (𝟭 SimplexCategory)).obj
    (Action.homogeneousBar G (𝟙_ (Action TopCat.{0} G)) ⋙ Action.forget _ _)
  let u : toTop.{0}.obj ⦋0⦌ := Classical.arbitrary _
  let q : ((F.obj (op ⦋0⦌)).obj ⦋0⦌ : TopCat.{0}) := ((fun _ => 1, PUnit.unit), u)
  have hg : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  exact barEG_free _ hg (coend.ι F ⦋0⦌ q) (Subsingleton.elim _ _)
