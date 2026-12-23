/-
The realisation of a cube-shaped diagram that is constant in one direction is contractible.
-/
import Canon.Lemmas.Burnside.CubeUp
import Canon.Lemmas.HomotopyCoherent.CylinderContraction

/-!
# Diagrams on the cube that are constant in one direction

For a coordinate `c` of the cube `2^n`, the pullback of a homotopy coherent diagram `G` along
the functor `Burnside.Cube.up c`, which sets the coordinate `c` to `1`, is a diagram that is
constant in the direction `c`.  The homotopy colimit of its extension to `2^n_+` is
contractible: the functor `up c` extends to `2^n_+`, the extension is idempotent, there is a
morphism from `up c x` to `x` and to the further object `∗` for every `x`, and the space at
`∗` is a point, so the general contraction of a pullback along an idempotent functor applies.
The extension of the pullback and the pullback of the extension are identified by a pointed
homeomorphism of the homotopy colimits.

## Main definitions

* `Burnside.CubePlus.up c`: the extension to `2^n_+` of the functor that sets the coordinate
  `c` to `1`.
* `Burnside.CubePlus.hocolimPullbackUpHomeomorph`: the homeomorphism from the homotopy colimit
  of the extension of the pullback onto the homotopy colimit of the pullback of the extension.

## Main results

* `Burnside.CubePlus.exists_contraction_hocolim_extend_pullback_up`: the contraction.
-/

universe w

open CategoryTheory HomotopyCoherentDiagram unitInterval

namespace Burnside

namespace CubePlus

variable {n : ℕ}

/-- The image of an object of `2^n_+` under the extension of the functor that sets the
coordinate `c` to `1`: the coordinate `c` of a vertex is set to `1`, and `∗` goes to `∗`. -/
def upObj (c : Fin n) : CubePlus n → CubePlus n
  | vertex v => vertex ((Cube.up c).obj v)
  | star => star

/-- A vertex whose coordinate `c` has been set to `1` is not the vertex `(0, …, 0)`. -/
theorem up_obj_ne_zero (c : Fin n) (v : Cube n) : (Cube.up c).obj v ≠ ⟨fun _ => false⟩ :=
  fun h => Bool.false_ne_true ((congrArg (fun w : Cube n => w.vertex c) h).symm.trans
    (Cube.up_obj_apply_self c v))

/-- Setting the coordinate `c` to `1` respects the morphisms of `2^n_+`. -/
theorem arrow_upObj (c : Fin n) :
    ∀ {x y : CubePlus n}, Arrow x y → Arrow (upObj c x) (upObj c y)
  | vertex _, vertex _, ⟨g⟩ => ⟨(Cube.up c).map g⟩
  | vertex v, star, _ => up_obj_ne_zero c v
  | star, star, _ => trivial

/-- There is a morphism of `2^n_+` from an object with the coordinate `c` set to `1` to the
object itself. -/
theorem arrow_upObj_self (c : Fin n) : ∀ x : CubePlus n, Arrow (upObj c x) x
  | vertex v => ⟨⟨⟨fun i => by
      by_cases hi : i = c
      · rw [hi, Cube.up_obj_apply_self]
        exact Bool.le_true _
      · rw [Cube.up_obj_apply_of_ne c v hi]⟩⟩⟩
  | star => trivial

/-- There is a morphism of `2^n_+` from an object with the coordinate `c` set to `1` to the
further object `∗`. -/
theorem arrow_upObj_star (c : Fin n) : ∀ x : CubePlus n, Arrow (upObj c x) star
  | vertex v => up_obj_ne_zero c v
  | star => trivial

/-- The extension to `2^n_+` of the functor of the cube that sets the coordinate `c` to `1`:
the coordinate `c` of a vertex is set to `1`, and `∗` goes to `∗`. -/
def up (c : Fin n) : CubePlus n ⥤ CubePlus n where
  obj := upObj c
  map g := ⟨⟨arrow_upObj c g.down.down⟩⟩

/-- Setting the coordinate `c` to `1` twice is setting it once. -/
theorem up_obj_up_obj (c : Fin n) : ∀ x : CubePlus n, (up c).obj ((up c).obj x) = (up c).obj x
  | vertex v => congrArg vertex
      (Cube.up_obj_of_apply_eq_true c (Cube.up_obj_apply_self c v))
  | star => rfl

variable {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}

/-- The identifications of the spaces of the extension of the pullback of a diagram along the
functor of the cube that sets the coordinate `c` to `1` with the spaces of the pullback of the
extended diagram along the extended functor. -/
def upSpaceHomeomorph (c : Fin n) :
    ∀ x : CubePlus n, Space (fun v => X ((Cube.up c).obj v)) x ≃ₜ Space X ((up c).obj x)
  | vertex v => Homeomorph.refl (X ((Cube.up c).obj v))
  | star => Homeomorph.refl PUnit

variable (G : HomotopyCoherentDiagram X base) (c : Fin n)

/-- The identifications of the spaces commute with the maps of the extension of the pullback
and of the pullback of the extension. -/
theorem pullback_up_map_upSpaceHomeomorph {x y : CubePlus n} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : Space (fun v => X ((Cube.up c).obj v)) x) :
    ((extend G).pullback (up c)).map p (t, upSpaceHomeomorph c x a) =
      upSpaceHomeomorph c y ((extend (G.pullback (Cube.up c))).map p (t, a)) := by
  cases y with
  | star => rfl
  | vertex w =>
    cases x with
    | star => cases eq_star_of_path p
    | vertex v =>
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      have hT : ∀ x : CubePlus n, x ≠ star →
          (up c ⋙ toCube n).obj x = (toCube n ⋙ Cube.up c).obj x := by
        intro x hx
        cases x with
        | vertex u => rfl
        | star => exact absurd rfl hx
      have hcl : ∀ {u u' : CubePlus n}, (u ⟶ u') → u' ≠ star → u ≠ star := by
        intro u u' f hu' hu
        subst hu
        cases u' with
        | vertex u'' => exact f.down.down.elim
        | star => exact hu' rfl
      have key := map_mapPath_of_obj_eq_on G (up c ⋙ toCube n) (toCube n ⋙ Cube.up c)
        (fun x => x ≠ star) hT hcl p (fun h => by cases h)
        (fun h => by cases h) t' a
      have e₁ : (up c ⋙ toCube n).toPrefunctor.mapPath p =
          (toCube n).toPrefunctor.mapPath ((up c).toPrefunctor.mapPath p) :=
        Prefunctor.mapPath_comp_apply (up c).toPrefunctor (toCube n).toPrefunctor p
      have e₂ : (toCube n ⋙ Cube.up c).toPrefunctor.mapPath p =
          (Cube.up c).toPrefunctor.mapPath ((toCube n).toPrefunctor.mapPath p) :=
        Prefunctor.mapPath_comp_apply (toCube n).toPrefunctor (Cube.up c).toPrefunctor p
      rw [e₁, e₂] at key
      exact key

/-- The pointed homeomorphism from the homotopy colimit of the extension of the pullback of a
diagram along the functor of the cube that sets the coordinate `c` to `1` onto the homotopy
colimit of the pullback of the extended diagram along the extended functor. -/
def hocolimPullbackUpHomeomorph :
    (Hocolim (extend (G.pullback (Cube.up c)))).right ≃ₜ
      (Hocolim ((extend G).pullback (up c))).right :=
  Hocolim.homeomorph (extend (G.pullback (Cube.up c))) ((extend G).pullback (up c))
    (upSpaceHomeomorph c)
    (fun x => by
      cases x with
      | vertex v => rfl
      | star => rfl)
    (fun p t a => pullback_up_map_upSpaceHomeomorph G c p t a)

/-- The homeomorphism of the two homotopy colimits keeps the base points. -/
theorem hocolimPullbackUpHomeomorph_pt :
    hocolimPullbackUpHomeomorph G c (Hocolim (extend (G.pullback (Cube.up c)))).pt =
      (Hocolim ((extend G).pullback (up c))).pt :=
  rfl

/-- **A diagram on the cube that is constant in one direction has a contractible
realisation.**  Let `G` be a homotopy coherent diagram on the cube `2^n` and `c` a coordinate.
The homotopy colimit of the extension to `2^n_+` of the pullback of `G` along the functor of
the cube that sets the coordinate `c` to `1` is contracted to its base point by a homotopy
fixing the base point. -/
theorem exists_contraction_hocolim_extend_pullback_up :
    ∃ K : C(I × (Hocolim (extend (G.pullback (Cube.up c)))).right,
        (Hocolim (extend (G.pullback (Cube.up c)))).right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (Hocolim (extend (G.pullback (Cube.up c)))).pt) ∧
        ∀ s, K (s, (Hocolim (extend (G.pullback (Cube.up c)))).pt) =
          (Hocolim (extend (G.pullback (Cube.up c)))).pt := by
  have hsub : Subsingleton (Space X ((up c).obj star)) :=
    inferInstanceAs (Subsingleton PUnit)
  obtain ⟨K, hK0, hK1, hKpt⟩ := Hocolim.exists_contraction_pullback_of_idempotent (extend G)
    (up c) (up_obj_up_obj c) (fun x => ⟨⟨arrow_upObj_self c x⟩⟩) star
    (fun x => ⟨⟨arrow_upObj_star c x⟩⟩)
  refine ⟨⟨fun q => (hocolimPullbackUpHomeomorph G c).symm
    (K (q.1, hocolimPullbackUpHomeomorph G c q.2)), ?_⟩, fun z => ?_, fun z => ?_, fun s => ?_⟩
  · exact (hocolimPullbackUpHomeomorph G c).symm.continuous.comp
      (K.continuous.comp (continuous_fst.prodMk
        ((hocolimPullbackUpHomeomorph G c).continuous.comp continuous_snd)))
  · exact ((congrArg (hocolimPullbackUpHomeomorph G c).symm (hK0 _))).trans
      ((hocolimPullbackUpHomeomorph G c).symm_apply_apply z)
  · exact (congrArg (hocolimPullbackUpHomeomorph G c).symm (hK1 _)).trans
      ((hocolimPullbackUpHomeomorph G c).symm_apply_eq.mpr
        (hocolimPullbackUpHomeomorph_pt G c).symm)
  · exact (congrArg (hocolimPullbackUpHomeomorph G c).symm
      ((congrArg (fun z => K (s, z)) (hocolimPullbackUpHomeomorph_pt G c)).trans
        (hKpt s))).trans ((hocolimPullbackUpHomeomorph G c).symm_apply_eq.mpr
        (hocolimPullbackUpHomeomorph_pt G c).symm)

end CubePlus

end Burnside
