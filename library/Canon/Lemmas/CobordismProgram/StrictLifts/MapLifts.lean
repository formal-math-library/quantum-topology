import Canon.Lemmas.CobordismProgram.StrictLifts.LiftGraph

/-!
# Maps of tangential structures act on the lifts of Gauss maps

A map of spaces over `BO(d)` sends the lifts of a Gauss map through the first space to those through
the second one, and homotopic maps over `BO(d)` induce homotopic maps of the simplicial sets of
smooth families with lifts.

## Main definitions

* `CobordismProgram.StrictLifts.liftsMap`: the map of simplicial sets.
* `CobordismProgram.StrictLifts.liftsMapHomotopy`: the homotopy of a homotopy over `BO(d)`.
-/

open Bundle CategoryTheory CobordismProgram.Topological HigherBord MonoidalCategory TopCat Topology
open scoped unitInterval

noncomputable section

namespace CobordismProgram.StrictLifts

variable {k l d : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {θ : C(X, infiniteGrassmannian d)} {q : C(Y, infiniteGrassmannian d)}
  {q' : C(Z, infiniteGrassmannian d)}
  {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)}

/-- The lift of the Gauss map composed with maps that depend on the parameter. -/
def mapLift (q : C(Y, infiniteGrassmannian d)) (h : ExtSimplex l → X → Y)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre q) k l) :=
  {z | ∃ t, (z.1, t) ∈ G ∧ z.2.proj = h z.1.1.2.2 t.proj ∧
    TangentialFibre.vec z.2.snd = TangentialFibre.vec t.snd}

/-- The composition is a lift of the Gauss map. -/
theorem IsLift.mapLift (hl : IsLift G) (h : ExtSimplex l → X → Y) : IsLift (mapLift q h G) :=
  fun _ ⟨_, ht, _, hv⟩ ↦ (congrArg DFunLike.coe hv).trans (hl _ ht)

/-- The composition is a structured family. -/
theorem isStructuredFamily_mapLift {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G) (hl : IsLift G)
    (h : C(ExtSimplex l × X, Y)) (hq : ∀ s x, q (h (s, x)) = θ x) :
    IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre q) d Ω
      (mapLift q (fun s x ↦ h (s, x)) G) := by
  obtain ⟨c, hGc, hc⟩ := hl.exists_eq_liftGraph hG
  have e : mapLift q (fun s x ↦ h (s, x)) G = liftGraph q fun x ↦ h (x.1.2.2, c x) := by
    ext z
    constructor
    · rintro ⟨t, ht, hp, hv⟩
      obtain ⟨hz, ht', hv'⟩ := hGc.subset ht
      exact ⟨hz, hp.trans (congrArg (fun x ↦ h (_, x)) ht'), (congrArg DFunLike.coe hv).trans hv'⟩
    · rintro ⟨hz, hp, hv⟩
      have hw : TangentialFibre.vec z.2.snd ∈ (θ (c ⟨_, hz⟩)).1 :=
        ((congrArg q hp).trans (hq _ _)) ▸ TangentialFibre.vec_mem z.2.snd
      exact ⟨⟨c ⟨_, hz⟩, ⟨_, hw⟩⟩, hGc.superset ⟨hz, rfl, hv⟩, hp, rfl⟩
  rw [e]
  exact isStructuredFamily_liftGraph hG hc ⟨fun x ↦ h (x.1.2.2, c x), by fun_prop⟩ fun x ↦ hq _ _

/-- The simplices of the lifts composed with maps that depend on the parameter. -/
def mapSimplex {L : SimplexCategoryᵒᵖ} (h : C(ExtSimplex L.unop.len × X, Y))
    (hq : ∀ s x, q (h (s, x)) = θ x) (G : (lifts θ k).obj L) : (lifts q k).obj L :=
  ⟨⟨mapLift q (fun s x ↦ h (s, x)) G.1.1, isStructuredFamily_mapLift G.1.2 G.2 h hq⟩,
    IsLift.mapLift (q := q) (G := G.1.1) G.2 fun s x ↦ h (s, x)⟩

/-- Maps of spaces over `BO(d)` act on the lifts of Gauss maps. -/
def liftsMap (h : C(X, Y)) (hq : ∀ x, q (h x) = θ x) (k : ℕ) :
    (lifts θ k : SSet) ⟶ (lifts q k : SSet) where
  app L := TypeCat.ofHom (mapSimplex (h.comp .snd) fun _ ↦ hq)
  naturality _ _ f := by
    ext G : 3
    exact Subtype.ext (Subtype.ext (Set.ext fun z ↦ Iff.rfl))

/-- The identity acts as the identity. -/
theorem liftsMap_id (k : ℕ) : liftsMap (q := θ) (.id X) (fun _ ↦ rfl) k = 𝟙 _ := by
  ext L G : 4
  refine Subtype.ext (Subtype.ext (Set.ext fun z ↦ ⟨?_, fun hz ↦ ⟨z.2, hz, rfl, rfl⟩⟩))
  rintro ⟨t, ht, hp, hv⟩
  obtain rfl : z.2 = t := ext_total hp hv
  exact ht

/-- The action is functorial. -/
theorem liftsMap_comp (h : C(X, Y)) (hq : ∀ x, q (h x) = θ x) (h' : C(Y, Z))
    (hq' : ∀ y, q' (h' y) = q y) (k : ℕ) :
    liftsMap h hq k ≫ liftsMap h' hq' k =
      liftsMap (h'.comp h) (fun x ↦ (hq' (h x)).trans (hq x)) k := by
  ext L G : 4
  refine Subtype.ext (Subtype.ext (Set.ext fun z ↦ ⟨?_, ?_⟩))
  · rintro ⟨t, ⟨t', ht', hp', hv'⟩, hp, hv⟩
    exact ⟨t', ht', hp.trans (congrArg h' hp'), hv.trans hv'⟩
  · rintro ⟨t, ht, hp, hv⟩
    have hw : TangentialFibre.vec t.snd ∈ (q (h t.proj)).1 :=
      (hq t.proj).symm ▸ TangentialFibre.vec_mem t.snd
    exact ⟨⟨h t.proj, ⟨_, hw⟩⟩, ⟨t, ht, rfl, rfl⟩, hp, hv⟩

/-- A homotopy of maps over `BO(d)` acts on the lifts of Gauss maps. -/
def liftsMapHomotopy (H : C(I × X, Y)) (hH : ∀ t x, q (H (t, x)) = θ x) (k : ℕ) :
    SSet.Homotopy (liftsMap (H.comp (.prodMk (.const _ 0) (.id X))) (hH 0) k)
      (liftsMap (H.comp (.prodMk (.const _ 1) (.id X))) (hH 1) k) where
  h :=
    { app := fun L ↦ TypeCat.ofHom fun x ↦ mapSimplex
        (H.comp (.prodMap ⟨time (SSet.stdSimplex.objEquiv x.2).toOrderHom, continuous_time _⟩
          (.id X))) (fun _ ↦ hH _) x.1
      naturality := fun L L' f ↦ by
        ext x : 3
        refine Subtype.ext (Subtype.ext ?_)
        change mapLift q (fun s y ↦ H (time ((SSet.stdSimplex.objEquiv x.2).toOrderHom ∘
          f.unop.toOrderHom) s, y)) (GraphInf.map f.unop.toOrderHom ⁻¹' x.1.1.1) =
            GraphInf.map f.unop.toOrderHom ⁻¹' mapLift q
              (fun s y ↦ H (time (SSet.stdSimplex.objEquiv x.2).toOrderHom s, y)) x.1.1.1
        rw [funext (time_comp _ _)]
        rfl }
  h₀ := by
    ext L G : 4
    exact Subtype.ext (Subtype.ext
      (congrArg (fun u : ExtSimplex _ → I ↦ mapLift q (fun s y ↦ H (u s, y)) G.1.1) time_zero))
  h₁ := by
    ext L G : 4
    exact Subtype.ext (Subtype.ext
      (congrArg (fun u : ExtSimplex _ → I ↦ mapLift q (fun s y ↦ H (u s, y)) G.1.1) time_one))
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end CobordismProgram.StrictLifts
