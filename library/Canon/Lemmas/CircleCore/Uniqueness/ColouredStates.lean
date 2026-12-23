/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Uniqueness.Annuli

/-!
# States in several colours

Let closed curves in `m` colours be given, and for every choice of colours a surface from the curves
of these colours up to a common closed curve. A state on the curves, continued along the surfaces,
gives a state on the common curve for every choice of colours. If the surfaces from the curves of a
single colour are annuli, the states for the single colours are arbitrary, and so are the morphisms
between them.

## Main definitions and results

* `AdditionalLemmas.CircleCore.ColouredSurfaces`: the curves and surfaces.
* `AdditionalLemmas.CircleCore.ColouredSurfaces.State`: the states.
* `AdditionalLemmas.CircleCore.ColouredSurfaces.exists_state`
* `AdditionalLemmas.CircleCore.ColouredSurfaces.exists_edge`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open AdditionalLemmas.Discs (Chain)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The Segal morphisms keep a single colour. -/
theorem ofFun_single {m : ℕ} (j : Fin m) :
    SegalGamma.ofFun (Pi.single j 1) = SegalGamma.segalMorphism m j :=
  SegalGamma.hom_ext (Fin.cases rfl fun i => by
    change (Pi.single j 1 : Fin m → Fin 2) i = if i.succ.val = j.succ.val then 1 else 0
    rw [Pi.single_apply]
    exact if_congr (by simp [Fin.ext_iff]) rfl rfl)

section Lifts

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : A ⟶ R)

/-- The sides of a chain of `A` are cells of the unit. -/
def IsLoop {m : SegalGamma} {a : ℕ} (z : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj) : Prop :=
  ∀ i : Fin 2, objMap (gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)) z ∈
    (unitCells A _ _).obj _

include h₀ hR hR' in
/-- States on closed curves in several colours, from those in every colour. -/
theorem exists_fill_members {m : ℕ} {g : ((grids A).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} (hg : IsLoop g)
    {γ : Fin m → @Quiver.Hom SegalGamma _ m (1 : ℕ)} (hγ : ∀ j, γ j = SegalGamma.segalMorphism m j)
    (y : ∀ j, (Fill f (objMap (gridsMap (γ j) (𝟙 _) (𝟙 _)) g)).Obj) :
    ∃ w : (Fill f g).Obj, ∀ j, objMap (Fill.fold f (γ j) rfl) w = y j := by
  obtain rfl : γ = SegalGamma.segalMorphism m := funext hγ
  exact exists_objMap_eq _ y fun {B C} i _ q hq =>
    exists_lift_members h₀ hR hR' (hasUnitSides_gridsHom h₀ f hg) _ i _ q hq

include h₀ hR hR' in
/-- Arrows of such states, with given ends. -/
theorem exists_fill_members_chain {m k : ℕ} {g : ((grids A).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj}
    (hg : IsLoop g) {γ : Fin m → @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (hγ : ∀ j, γ j = SegalGamma.segalMorphism m j) (x : Fin (k + 1) → (Fill f g).Obj)
    (y : ∀ j, Chain (Fill f (objMap (gridsMap (γ j) (𝟙 _) (𝟙 _)) g)) k)
    (hxy : ∀ i j, objMap (Fill.fold f (γ j) rfl) (x i) = (y j).vertex i) :
    ∃ w : Chain (Fill f g) k, (∀ i, w.vertex i = x i) ∧
      ∀ j, w.map (Fill.fold f (γ j) rfl) = y j := by
  obtain rfl : γ = SegalGamma.segalMorphism m := funext hγ
  exact exists_chain_map_eq _ x y hxy fun {B C} i _ w q hq =>
    exists_lift_members h₀ hR hR' (hasUnitSides_gridsHom h₀ f hg) _ i w q hq

variable {m : SegalGamma} {z : ((grids A).obj (m, op ⦋1⦌, op ⦋1⦌)).Obj}
  {c : ((grids A).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} (hz : IsLoop z)
  (h : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 1)) z = c)

include h₀ hR hR' hz in
/-- A surface can be put above states, relative to any part. -/
theorem rlp_fill_part : (MorphismProperty.monomorphisms _).rlp (Fill.face f 1 h) :=
  rlp_fillingsFace_last h₀ hR (fun m => (hR'.1 m).1) (hasUnitSides_gridsHom h₀ f hz)
    ((objMap_gridsHom_comm f _ z).symm.trans (congrArg _ h))

include h₀ hR hR' hz in
/-- A surface can be put above a state. -/
theorem exists_fill_part (y : (Fill f c).Obj) :
    ∃ t : (Fill f z).Obj, objMap (Fill.face f 1 h) t = y := by
  obtain ⟨t, ht⟩ := exists_objMap_eq (fun _ : Unit => Fill.face f 1 h) (fun _ => y)
    fun {B C} i _ q hq => by
      have sq : CommSq q i (Fill.face f 1 h) (constHom y C) := ⟨hq ()⟩
      have := (rlp_fill_part h₀ hR hR' f hz h i ‹Mono i›).sq_hasLift sq
      exact ⟨sq.lift, sq.fac_left, fun _ => sq.fac_right⟩
  exact ⟨t, ht ()⟩

include h₀ hR hR' hz in
/-- A surface can be put above an arrow of states, with given ends. -/
theorem exists_fill_part_chain {k : ℕ} (x : Fin (k + 1) → (Fill f z).Obj) (y : Chain (Fill f c) k)
    (hxy : ∀ i, objMap (Fill.face f 1 h) (x i) = y.vertex i) :
    ∃ t : Chain (Fill f z) k, (∀ i, t.vertex i = x i) ∧ t.map (Fill.face f 1 h) = y := by
  obtain ⟨t, hx, ht⟩ := exists_chain_map_eq (fun _ : Unit => Fill.face f 1 h) x (fun _ => y)
    (fun i _ => hxy i) fun {B C} i _ w q hq => by
      have sq : CommSq q i (Fill.face f 1 h) (w ()) := ⟨hq ()⟩
      have := (rlp_fill_part h₀ hR hR' f hz h i ‹Mono i›).sq_hasLift sq
      exact ⟨sq.lift, sq.fac_left, fun _ => sq.fac_right⟩
  exact ⟨t, hx, ht ()⟩

end Lifts

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {m : ℕ}
  {c : ((grids A).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj}

variable (m c) in
/-- **Closed curves in `m` colours**, with surfaces from those of some colours up to the closed
curve `c`: for `γ` from those of the colours `i` with `γ i = 1`. -/
structure ColouredSurfaces where
  /-- The curves. -/
  curves : ((grids A).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj
  isLoop_curves : IsLoop curves
  /-- The surfaces. -/
  surface : (Fin m → Fin 2) → ((grids A).obj ((1 : ℕ), op ⦋1⦌, op ⦋1⦌)).Obj
  isLoop_surface γ : IsLoop (surface γ)
  face_one γ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) (surface γ) =
    objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) curves
  face_zero γ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) (surface γ) = c

namespace ColouredSurfaces

/-- The surfaces from the curves of a single colour are annuli. -/
def IsAnnular (P : ColouredSurfaces m c) : Prop :=
  ∀ j, ∃ e : SSet.Edge (P.surface (Pi.single j 1))
      (objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.σ 0)) c),
    ∀ i : Fin 2, ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ e.edge ∈
      (unitCells A _ _).obj _

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : A ⟶ R) (P : ColouredSurfaces m c)
  {k : ℕ}

variable (k) in
/-- **A state on the curves**, continued along the surfaces. -/
structure State where
  /-- The state on the curves. -/
  low : Chain (Fill f P.curves) k
  /-- The states on the curves of some colours, with the surface above them. -/
  part γ : Chain (Fill f (P.surface γ)) k
  /-- The states that they give on the closed curve `c`. -/
  value : (Fin m → Fin 2) → Chain (Fill f c) k
  map_one γ : (part γ).map (Fill.face f 1 (P.face_one γ)) =
    low.map (Fill.fold f (SegalGamma.ofFun γ) rfl)
  map_zero γ : (part γ).map (Fill.face f 0 (P.face_zero γ)) = value γ

variable {f P}

/-- The vertex `i` of a chain of 3-morphisms. -/
@[simps]
def State.vertex (i : Fin (k + 1)) (s : P.State f k) : P.State f 0 where
  low := s.low.vertex i
  part γ := (s.part γ).vertex i
  value γ := (s.value γ).vertex i
  map_one γ := ((s.part γ).vertex_map _ i).symm.trans
    ((congrArg (Chain.vertex i) (s.map_one γ)).trans (s.low.vertex_map _ i))
  map_zero γ := ((s.part γ).vertex_map _ i).symm.trans (congrArg (Chain.vertex i) (s.map_zero γ))

/-- States are determined by those on the curves and below the surfaces. -/
theorem State.eq_of_part : ∀ {s s' : P.State f k}, s.low = s'.low → (∀ γ, s.part γ = s'.part γ) →
    s = s' := by
  rintro ⟨l, p, v, _, hv⟩ ⟨l', p', v', _, hv'⟩ (rfl : l = l') h
  obtain rfl : p = p' := funext h
  obtain rfl : v = v' := funext fun γ => (hv γ).symm.trans (hv' γ)
  rfl

theorem single_injective {i j : Fin m} (h : (Pi.single i 1 : Fin m → Fin 2) = Pi.single j 1) :
    i = j := by
  by_contra hij
  simpa [hij] using congrFun h i

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)

include h₀ hR hR' in
/-- **States on `c` come from one in several colours**, if the surfaces of the single colours are
annuli. -/
theorem exists_state (hP : P.IsAnnular) (x : Fin m → hoCat (Fill f c)) :
    ∃ s : P.State f 0, ∀ j, Nonempty (hoCat.mk (s.value (Pi.single j 1)) ≅ x j) := by
  have h (j : Fin m) : ∃ t : (Fill f (P.surface (Pi.single j 1))).Obj,
      Nonempty (hoCat.mk (objMap (Fill.face f 0 (P.face_zero _)) t) ≅ x j) := by
    obtain ⟨e, he⟩ := hP j
    let G := hoCat.map (Fill.face f 0 (P.face_zero (Pi.single j 1)))
    have : G.IsEquivalence := isEquivalence_face_zero h₀ hR hR'.1 f _ (P.isLoop_surface _) e he
    exact ⟨(G.objPreimage (x j)).as, ⟨G.objObjPreimageIso (x j)⟩⟩
  choose t ht using h
  obtain ⟨low, hlow⟩ := exists_fill_members h₀ hR hR' f P.isLoop_curves ofFun_single
    fun j => objMap (Fill.face f 1 (P.face_one (Pi.single j 1))) (t j)
  have h' (γ : Fin m → Fin 2) : ∃ t : (Fill f (P.surface γ)).Obj,
      objMap (Fill.face f 1 (P.face_one γ)) t =
        objMap (Fill.fold f (SegalGamma.ofFun γ) rfl) low ∧
      ∀ i, Pi.single i 1 = γ →
        Nonempty (hoCat.mk (objMap (Fill.face f 0 (P.face_zero γ)) t) ≅ x i) := by
    by_cases hγ : ∃ i, Pi.single i 1 = γ
    · obtain ⟨i, rfl⟩ := hγ
      refine ⟨t i, (hlow i).symm, fun i' hi => ?_⟩
      obtain rfl := single_injective hi
      exact ht i'
    · obtain ⟨t, ht⟩ := exists_fill_part h₀ hR hR' f (P.isLoop_surface γ) (P.face_one γ)
        (objMap (Fill.fold f _ rfl) low)
      exact ⟨t, ht, fun i hi => (hγ ⟨i, hi⟩).elim⟩
  choose part h₁ h₂ using h'
  exact ⟨⟨low, part, fun γ => objMap (Fill.face f 0 (P.face_zero γ)) (part γ), h₁, fun _ => rfl⟩,
    fun j => h₂ _ j rfl⟩

include h₀ hR hR' in
/-- **Morphisms between the states on `c` for the single colours come from one between states in
several colours**, with given ends. -/
theorem exists_edge (hP : P.IsAnnular) {s s' : P.State f 0}
    (φ : ∀ j, hoCat.mk (s.value (Pi.single j 1)) ⟶ hoCat.mk (s'.value (Pi.single j 1))) :
    ∃ e : P.State f 1, e.vertex 0 = s ∧ e.vertex 1 = s' ∧
      ∀ j, HEq (e.value (Pi.single j 1)).hom (φ j) := by
  obtain ⟨low, part, value, h₁, h₂⟩ := s
  obtain ⟨low', part', value', h₁', h₂'⟩ := s'
  obtain rfl : (fun γ => (part γ).map (Fill.face f 0 (P.face_zero γ))) = value := funext h₂
  obtain rfl : (fun γ => (part' γ).map (Fill.face f 0 (P.face_zero γ))) = value' := funext h₂'
  have h (j : Fin m) : ∃ t : Chain (Fill f (P.surface (Pi.single j 1))) 1,
      (∀ i : Fin 2, t.vertex i = ![part (Pi.single j 1), part' (Pi.single j 1)] i) ∧
        HEq (t.map (Fill.face f 0 (P.face_zero (Pi.single j 1)))).hom (φ j) := by
    obtain ⟨e, he⟩ := hP j
    obtain ⟨t, h₀, h₁, h⟩ :=
      exists_chain_face_zero h₀ hR hR'.1 f _ (P.isLoop_surface _) e he (φ j)
    exact ⟨t, Fin.forall_fin_two.2 ⟨h₀, h₁⟩, h⟩
  choose t ht hφ using h
  obtain ⟨w, hw, hw'⟩ := exists_fill_members_chain h₀ hR hR' f P.isLoop_curves ofFun_single
    ![low, low'] (fun j => (t j).map (Fill.face f 1 (P.face_one (Pi.single j 1)))) fun i j => by
      refine Eq.trans ?_ ((congrArg _ (ht j i)).symm.trans ((t j).vertex_map _ i).symm)
      fin_cases i
      · exact (h₁ (Pi.single j 1)).symm
      · exact (h₁' (Pi.single j 1)).symm
  have h (γ : Fin m → Fin 2) : ∃ u : Chain (Fill f (P.surface γ)) 1,
      (∀ i : Fin 2, u.vertex i = ![part γ, part' γ] i) ∧
        u.map (Fill.face f 1 (P.face_one γ)) =
          w.map (Fill.fold f (SegalGamma.ofFun γ) rfl) ∧
        ∀ i, Pi.single i 1 = γ → HEq (u.map (Fill.face f 0 (P.face_zero γ))).hom (φ i) := by
    by_cases hγ : ∃ i, Pi.single i 1 = γ
    · obtain ⟨i, rfl⟩ := hγ
      refine ⟨t i, ht i, (hw' i).symm, fun i' hi => ?_⟩
      obtain rfl := single_injective hi
      exact hφ i'
    · obtain ⟨u, hu, hu'⟩ := exists_fill_part_chain h₀ hR hR' f (P.isLoop_surface γ)
        (P.face_one γ) ![part γ, part' γ] (w.map (Fill.fold f _ rfl)) fun i => by
          refine Eq.trans ?_ ((congrArg _ (hw i)).symm.trans (w.vertex_map _ i).symm)
          fin_cases i
          · exact h₁ γ
          · exact h₁' γ
      exact ⟨u, hu, hu', fun i hi => (hγ ⟨i, hi⟩).elim⟩
  choose u hu hu' hu'' using h
  exact ⟨⟨w, u, fun γ => (u γ).map (Fill.face f 0 (P.face_zero γ)), hu', fun _ => rfl⟩,
    State.eq_of_part (hw 0) fun γ => hu γ 0, State.eq_of_part (hw 1) fun γ => hu γ 1,
    fun j => hu'' _ j rfl⟩

end ColouredSurfaces

end AdditionalLemmas.CircleCore

end
