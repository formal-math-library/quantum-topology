/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Nested
import Canon.Lemmas.CircleCore.Uniqueness.Moves

/-!
# States over discs in several colours

Let discs of the plane in several colours be given, and for every choice of colours a surface from
the circles round them up to the bounding circle. A state on the circles gives one on the bounding
circle for every choice of colours. Two parts of the colours give a pair of states.

## Main definitions and results

* `AdditionalLemmas.CircleCore.DiscFamily.surfaces`: the circles and surfaces.
* `AdditionalLemmas.CircleCore.DiscFamily.exists_surfaces`: there are such surfaces, with annuli over the
  single discs.
* `AdditionalLemmas.CircleCore.DiscFamily.continuation`: a state, continued in some of the colours.
* `AdditionalLemmas.CircleCore.DiscFamily.isPair_fold`: the pairs of states.
* `AdditionalLemmas.CircleCore.DiscFamily.exists_isIsotopic`: the surfaces may move.
* `AdditionalLemmas.CircleCore.DiscFamily.exists_isRaised`: a lower part of the surfaces may be counted
  with the state.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore.DiscFamily

open Discs

variable {m : ℕ} {F : DiscFamily m} {a : ℝ}

theorem isLoop_circles : IsLoop (F.circles a) :=
  Circles.side_cell_mem_unitCells fun _ => F.isHeight_one a

theorem IsOver.region {Z : SurfaceFamily 0} {F : DiscFamily 1} (h : IsOver Z F a) :
    ∀ q ∈ region Z.discs, HigherFusion.circleHeight q < 9 / 8 := by
  rw [h.discs]
  exact fun q => F.circleHeight_lt_of_mem_region

theorem IsOver.isLoop {Z : SurfaceFamily 0} {F : DiscFamily 1} (h : IsOver Z F a) :
    IsLoop Z.bordism := by
  rw [SurfaceFamily.bordism_eq h.region]
  exact Circles.side_cell_mem_unitCells fun _ => SurfaceFamily.isHeight h.region 0

/-- The discs of a single colour. -/
theorem IsOver.discs_single {Z : SurfaceFamily 0} {j : Fin m}
    (hZ : IsOver Z (F.fold (Pi.single j 1 : Fin m → Fin 2)) a) : Z.discs = F.discs j :=
  hZ.discs.trans (congrArg _ (F.fold_single fun β => by simp [Pi.single_apply]))

/-- **Surfaces over discs in several colours**, one for every choice of colours. -/
@[simps]
def surfaces {Z : (Fin m → Fin 2) → SurfaceFamily 0} (hZ : ∀ γ, IsOver (Z γ) (F.fold γ) a) :
    ColouredSurfaces m circle where
  curves := F.circles a
  isLoop_curves := isLoop_circles
  surface γ := (Z γ).bordism
  isLoop_surface γ := (hZ γ).isLoop
  face_one γ := (hZ γ).face_one.trans (F.fold_circles γ).symm
  face_zero γ := (Z γ).face_zero

/-- **Surfaces up to the bounding circle, with annuli over the single discs**, if they begin far
enough down. -/
theorem exists_surfaces {m : ℕ} (F : DiscFamily m) (hF : ∀ j, ∃ d, F.discs j = {d}) :
    ∃ A : ℝ, ∀ a ≤ A, ∃ (Z : (Fin m → Fin 2) → SurfaceFamily 0)
      (hZ : ∀ γ, IsOver (Z γ) (F.fold γ) a), (surfaces hZ).IsAnnular := by
  have h (j : Fin m) : ∃ d, (F.fold (Pi.single j 1 : Fin m → Fin 2)).discs 0 = {d} := by
    rw [F.fold_single (β := j) fun β => by simp [Pi.single_apply]]
    exact hF j
  choose d hd using h
  choose A hA using fun j => exists_isOver_slide (hd j)
  obtain ⟨A', hA'⟩ := (Set.finite_range A).bddBelow
  refine ⟨min A' (-7 / 4), fun a ha => ?_⟩
  have h (γ : Fin m → Fin 2) : ∃ Z, IsOver Z (F.fold γ) a ∧ ∀ j, Pi.single j 1 = γ →
      ∃ e : SSet.Edge Z.bordism (objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.σ 0)) circle),
        ∀ i : Fin 2, ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ e.edge ∈
          (unitCells (PBordFrGamma 3 3) _ _).obj _ := by
    by_cases hγ : ∃ j, Pi.single j 1 = γ
    · obtain ⟨j, rfl⟩ := hγ
      obtain ⟨Z, hZ, e⟩ := hA j a ((ha.trans (min_le_left _ _)).trans (hA' ⟨j, rfl⟩))
      exact ⟨Z, hZ, fun _ _ => e⟩
    · obtain ⟨Z, hZ⟩ := exists_isOver (F.fold γ) (a := a) (by linarith [min_le_right A' (-7 / 4)])
      exact ⟨Z, hZ, fun j hj => (hγ ⟨j, hj⟩).elim⟩
  choose Z hZ e using h
  exact ⟨Z, hZ, fun j => e _ j rfl⟩

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R} {k : ℕ}

/-- States below bordisms are determined by their cells. -/
theorem filled_ext {b : ℕ} {u u' : Filled f m b k} (h : u.bordism = u'.bordism)
    (h' : u.cell.1 = u'.cell.1) : u = u' := by
  obtain ⟨z, x⟩ := u
  obtain ⟨z', x'⟩ := u'
  obtain rfl : z = z' := h
  exact congrArg (Sigma.mk _) (Subtype.ext h')

/-- The colours `σ`, and then `γ`. -/
def after {m' m'' : ℕ} (σ : Fin m → Fin (m' + 1)) (γ : Fin m' → Fin (m'' + 1)) :
    Fin m → Fin (m'' + 1) :=
  fun β => Fin.cases 0 γ (σ β)

/-- The discs of some of the colours. -/
theorem IsOver.discs_after {m' : ℕ} {Z : SurfaceFamily 0} {σ : Fin m → Fin (m' + 1)}
    {γ : Fin m → Fin 2} {j : Fin m'} (hγ : after σ (Pi.single j 1) = γ)
    (hZ : IsOver Z (F.fold γ) a) : Z.discs = (F.fold σ).discs j := by
  subst hγ
  exact IsOver.discs_single ((F.fold_fold σ _).symm ▸ hZ)

/-- Structure maps of two changes of colours. -/
theorem gridsMap_after {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {m' m'' b : ℕ}
    (σ : Fin m → Fin (m' + 1)) (γ : Fin m' → Fin (m'' + 1)) :
    gridsMap (R := A) (SegalGamma.ofFun σ) (𝟙 ⦋1⦌) (𝟙 ⦋b⦌) ≫
        gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _) =
      gridsMap (SegalGamma.ofFun (after σ γ)) (𝟙 _) (𝟙 _) := by
  have h : SegalGamma.ofFun σ ≫ SegalGamma.ofFun γ = SegalGamma.ofFun (after σ γ) :=
    SegalGamma.hom_ext (Fin.cases rfl fun _ => rfl)
  rw [← Functor.map_comp, ← h]
  rfl

/-- Two changes of colours. -/
theorem filled_fold_fold {m' m'' b : ℕ} (u : Filled f m b k) (σ : Fin m → Fin (m' + 1))
    (γ : Fin m' → Fin (m'' + 1)) : (u.fold σ).fold γ = u.fold (after σ γ) :=
  filled_ext (congrArg (fun t => objMap t u.bordism) (gridsMap_after σ γ))
    (congrArg (fun t => (t.app _).app _ u.cell.1) (gridsMap_after (A := R) σ γ))

variable {Z : (Fin m → Fin 2) → SurfaceFamily 0} {hZ : ∀ γ, IsOver (Z γ) (F.fold γ) a}

/-- The state in some colours, continued along its surface. -/
def continuation (s : (surfaces hZ).State f k) (γ : Fin m → Fin 2) :
    Continuation f (s.value γ) :=
  ⟨Z γ, s.part γ, congrArg Subtype.val (s.map_zero γ)⟩

theorem continuation_face (s : (surfaces hZ).State f k) (γ : Fin m → Fin 2) :
    (continuation s γ).chain.face 1 = Filled.fold γ ⟨F.circles a, s.low⟩ :=
  filled_ext ((surfaces hZ).face_one γ) (congrArg Subtype.val (s.map_one γ))

/-- The discs of the first part come before those of the second one. -/
abbrev IsOrdered (D D' : Set ((ℝ × ℝ) × ℝ × ℝ)) : Prop := IsAbove D D' ∨ IsLeftOf D D'

/-- Two parts of the colours give a pair of states. -/
theorem isPair_fold (s : (surfaces hZ).State f k) {v : Filled f 2 0 k} {σ : Fin m → Fin 3}
    (hv : v = Filled.fold σ ⟨F.circles a, s.low⟩) {γ₁ γ₂ γ : Fin m → Fin 2}
    (h₁ : after σ (Pi.single 0 1) = γ₁) (h₂ : after σ (Pi.single 1 1) = γ₂) (h : after σ 1 = γ)
    (ho : IsOrdered (Z γ₁).discs (Z γ₂).discs) :
    IsPair v (continuation s γ₁) (continuation s γ₂) (continuation s γ) := by
  subst hv
  have key {γ : Fin m → Fin 2} {γ' γ'' : Fin 2 → Fin 2} (h : after σ γ' = γ) (h' : γ' = γ'') :
      (continuation s γ).chain.face 1 =
        (Filled.fold σ ⟨F.circles a, s.low⟩).fold γ'' := by
    subst h h'
    exact (continuation_face s _).trans (filled_fold_fold _ σ γ').symm
  exact ⟨key h₁ (by decide), key h₂ (by decide), key h (by decide), ho⟩

/-- Two changes of colours of states. -/
theorem fold_comp_fold {m' m'' b : ℕ} {σ : Fin m → Fin (m' + 1)} {γ : Fin m' → Fin (m'' + 1)}
    {z : (Bord m b).Obj} {z' : (Bord m' b).Obj} {z'' : (Bord m'' b).Obj}
    (h : objMap (gridsMap (SegalGamma.ofFun σ) (𝟙 _) (𝟙 _)) z = z')
    (h' : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) z' = z'')
    (h'' : objMap (gridsMap (SegalGamma.ofFun (after σ γ)) (𝟙 _) (𝟙 _)) z = z'') :
    Fill.fold f (SegalGamma.ofFun σ) h ≫ Fill.fold f (SegalGamma.ofFun γ) h' =
      Fill.fold f (SegalGamma.ofFun (after σ γ)) h'' := by
  rw [← cancel_mono (fillingsι _)]
  exact congrArg (fun t => fillingsι _ ≫ t) (gridsMap_after (A := R) σ γ)

/-- New names for the colours of a state. -/
def foldState {m' : ℕ} (s : (surfaces hZ).State f k) (σ : Fin m → Fin (m' + 1)) :
    (surfaces (F := F.fold σ) (a := a) (Z := fun γ => Z (after σ γ)) fun γ =>
      (F.fold_fold σ γ).symm ▸ hZ (after σ γ)).State f k where
  low := s.low.map (Fill.fold f (SegalGamma.ofFun σ) (F.fold_circles σ))
  part γ := s.part (after σ γ)
  value γ := s.value (after σ γ)
  map_one γ := by
    have key {c c' : (Bord 1 0).Obj} (hc : c = c') {h : _ = c} {h' : _ = c}
        (e : (s.part (after σ γ)).map (Fill.face f 1 h) = s.low.map (Fill.fold f _ h')) :
        (s.part (after σ γ)).map (Fill.face f 1 (h.trans hc)) =
          s.low.map (Fill.fold f (SegalGamma.ofFun (after σ γ)) (h'.trans hc)) := by
      subst hc
      exact e
    have hc : objMap (gridsMap (SegalGamma.ofFun (after σ γ)) (𝟙 _) (𝟙 _)) (F.circles a) =
        objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) ((F.fold σ).circles a) := by
      rw [fold_circles, fold_circles, fold_fold]
      rfl
    exact (key hc (s.map_one (after σ γ))).trans
      (congrArg (fun t => s.low.map t) (fold_comp_fold (F.fold_circles σ) rfl _).symm)
  map_zero γ := s.map_zero (after σ γ)

section Moves

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))

include h₀ hR in
/-- **The surfaces above a state may move.** -/
theorem exists_isIsotopic {Z' : (Fin m → Fin 2) → SurfaceFamily 0}
    (hZ' : ∀ γ, IsOver (Z' γ) (F.fold γ) a) (s : (surfaces hZ).State f 0) :
    ∃ part h₁ h₂, ∀ γ, IsIsotopic (continuation s γ)
      (continuation (⟨s.low, part, s.value, h₁, h₂⟩ : (surfaces hZ').State f 0) γ) := by
  have h (γ : Fin m → Fin 2) := SurfaceFamily.exists_edge (hZ γ).region (Z' := Z' γ)
    ((hZ' γ).discs.trans (hZ γ).discs.symm) ((hZ' γ).level.trans (hZ γ).level.symm)
  choose P e hP₀ hP₁ he he' using h
  have h (γ : Fin m → Fin 2) := exists_moved_state h₀ hR f (e γ) (he' γ) (s.part γ)
  choose part t ht hp using h
  exact ⟨part, fun γ => (hp γ 1 _ _).trans (s.map_one γ),
    fun γ => (hp γ 0 _ _).trans (s.map_zero γ), fun γ => ⟨P γ, t γ, hP₀ γ, hP₁ γ, he γ ▸ ht γ⟩⟩

/-- Faces and changes of colours of bordisms commute. -/
theorem face_fold_bordism {m m' : SegalGamma} {b : ℕ} (γ : m ⟶ m') (i : Fin (b + 2))
    {u : ((grids (PBordFrGamma 3 3)).obj (m, op ⦋1⦌, op ⦋b + 1⦌)).Obj} {g}
    (hu : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) u = g) :
    objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) (objMap (gridsMap γ (𝟙 _) (𝟙 _)) u) =
      objMap (gridsMap γ (𝟙 _) (𝟙 _)) g := by
  subst hu
  have h : gridsMap (R := PBordFrGamma 3 3) γ (𝟙 ⦋1⦌) (𝟙 ⦋b + 1⦌) ≫
      gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i) =
        gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i) ≫ gridsMap γ (𝟙 _) (𝟙 _) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Prod.ext rfl ((Category.id_comp _).trans (Category.comp_id _).symm)))
  exact congrArg (fun t => objMap t u) h

include h₀ hR in
/-- **A lower part of the surfaces may be counted with the state.** -/
theorem exists_isRaised (hR' : IsSymmetricMonoidal R) {F G : DiscFamily m} {a b : ℝ}
    (hFG : ∀ β, IsInside (F.discs β) (G.discs β)) (hab : a + 7 / 4 ≤ b)
    {Z : (Fin m → Fin 2) → SurfaceFamily 0} (hZ : ∀ γ, IsOver (Z γ) (G.fold γ) b) :
    ∃ (Z' : (Fin m → Fin 2) → SurfaceFamily 0) (hZ' : ∀ γ, IsOver (Z' γ) (F.fold γ) a),
      ∀ s : (surfaces hZ').State f 0, ∃ (U : Filled f m 1 0) (low : _) (part : _) (h₁ : _) (h₂ : _),
        U.face 1 = ⟨F.circles a, s.low⟩ ∧ U.face 0 = ⟨G.circles b, low⟩ ∧
          ∀ γ, IsRaised (U.fold γ) (continuation s γ)
            (continuation (⟨low, part, s.value, h₁, h₂⟩ : (surfaces hZ).State f 0) γ) := by
  obtain ⟨u, hu₁, hu₀, hu, h⟩ := exists_raise hFG hab hZ
  choose k Z' hZ' hk₂ hk₁ hk₀ hk using h
  refine ⟨Z', hZ', fun s => ?_⟩
  obtain ⟨T, hT⟩ := exists_fill_part h₀ hR hR' f hu hu₁ s.low
  have h (γ : Fin m → Fin 2) := exists_raised_state h₀ hR f (hk₂ γ) (hk₁ γ) (hk₀ γ)
    (face_fold_bordism _ 1 hu₁) (face_fold_bordism _ 0 hu₀) ((surfaces hZ').face_one γ)
    ((surfaces hZ').face_zero γ) ((surfaces hZ).face_one γ) ((surfaces hZ).face_zero γ) hR' (hk γ)
    (objMap (Fill.fold f _ rfl) T) (s.part γ) ((s.map_one γ).trans
      ((face_fold f _ 1 hu₁ rfl rfl _ T).trans (congrArg _ hT)).symm)
  choose y hy₂ hy₁ hy hy₀ using h
  exact ⟨⟨u, T⟩, objMap (Fill.face f 0 hu₀) T, fun γ => objMap (Fill.face f 0 (hk₀ γ)) (y γ),
    fun γ => (hy γ).trans (face_fold f _ 0 hu₀ rfl rfl _ T), fun γ => (hy₀ γ).trans (s.map_zero γ),
    filled_ext hu₁ (congrArg Subtype.val hT), filled_ext hu₀ rfl, fun γ =>
      ⟨⟨k γ, y γ⟩, filled_ext (hk₂ γ) (congrArg Subtype.val (hy₂ γ)),
        filled_ext (hk₁ γ) (congrArg Subtype.val (hy₁ γ)), filled_ext (hk₀ γ) rfl⟩⟩

include h₀ hR in
/-- There are states on the bounding circle, for instance that of a disc. -/
theorem nonempty_states (hR' : IsSymmetricMonoidal R) : Nonempty (Fill f circle).Obj := by
  let F : DiscFamily 0 := ⟨nofun, fun {β} => β.elim0, fun {β} => β.elim0, fun {β} => β.elim0⟩
  obtain ⟨A, hA⟩ := exists_surfaces F nofun
  obtain ⟨Z, hZ, hZA⟩ := hA A le_rfl
  obtain ⟨s, -⟩ := ColouredSurfaces.exists_state (f := f) h₀ hR hR' hZA ![]
  exact ⟨s.value 0⟩

end Moves

end AdditionalLemmas.CircleCore.DiscFamily

end
