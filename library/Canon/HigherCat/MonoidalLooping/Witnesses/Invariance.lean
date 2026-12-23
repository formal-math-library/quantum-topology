import Canon.HigherCat.MonoidalLooping.Witnesses.Connected
import Canon.HigherCat.MonoidalLooping.Witnesses.Replacement
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.HigherCat.Contractible

/-!
# The looping relation depends on higher categories only up to equivalence

Whether the `E_k`-monoidal `(∞, n)`-category `D` is the k-fold looping of `C` at `x` depends on `C`,
on `x` and on `D` only up to equivalence. When the levels of `C` are discrete, the map from the bar
construction of `D` to `C` may be taken as a map of simplicial spaces.

## Main statements

* `ComplementaryLemmas.isLoopingOf_iff_of_isWeakEquivalence`
* `ComplementaryLemmas.isLoopingOf_iff_of_bar`
* `ComplementaryLemmas.isLoopingOf_iff_exists_hom_of_discrete`
-/

universe u

open CategoryTheory Opposite CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas

variable {n k : ℕ}

/-- The levels of the bar construction of an `E_k`-monoidal `(∞, n)`-category are Kan complexes. -/
theorem kanComplex_bar (D : EnMonoidalCategory.{u} k n) (K : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (D.bar.obj K) :=
  D.isIteratedMonoid.isHybrid.2.1 _

/-- A map of simplicial spaces out of the bar construction itself that is an equivalence on the
k-fold loopings makes `D` the looping of its target. -/
theorem isLoopingOf_of_hom {D : EnMonoidalCategory.{u} k n} {C : NUpleSimplicialSpace.{u} (n + k)}
    {x : C.Obj} (f : D.bar ⟶ C) (d : D.bar.Obj) (h : objMap f d = x)
    (hu : ∀ hk : k = 0, D.unit hk = d) (hf : IsDwyerKanEquivalence (iteratedLoopingMap k f h)) :
    IsLoopingOf D C x :=
  ⟨D.bar, 𝟙 _, f, d, h, (kanComplex_bar D), fun _ => isWeakEquivalence_id _, hu, hf⟩

/-- A space that is equivalent to the bar construction is an (n+k)-fold Segal space. -/
theorem isNFoldSegal_of_isWeakEquivalence_bar {D : EnMonoidalCategory.{u} k n}
    {W : NUpleSimplicialSpace.{u} (n + k)} (p : W ⟶ D.bar) (kW : ∀ K, SSet.KanComplex (W.obj K))
    (hp : ∀ K, IsWeakEquivalence (p.app K)) : IsNFoldSegal W :=
  (isNFoldSegal_iff_of_levelwise p kW (kanComplex_bar D) hp).2 D.isNFoldSegal_bar

/-- A space that is equivalent to the bar construction is connected below degree `k`. -/
theorem isJConnected_of_isWeakEquivalence_bar {D : EnMonoidalCategory.{u} k n}
    {W : NUpleSimplicialSpace.{u} (n + k)} (p : W ⟶ D.bar) (hp : ∀ K, IsWeakEquivalence (p.app K))
    (j : ℕ) (hj : j < k) : IsJConnected j W := fun i hi K =>
  (isWeakEquivalence_toUnit_iff (hp _)).2 (D.isJConnected_bar j hj i hi K)

/-- If `D` is the looping of `C'` at `x'`, it is the looping of every `C` with a levelwise weak
homotopy equivalence to `C'`, at every object whose image lies in the path component of `x'`. -/
theorem isLoopingOf_of_isWeakEquivalence {D : EnMonoidalCategory.{u} k n}
    {C C' : NUpleSimplicialSpace.{u} (n + k)} (hC : IsNFoldSegal C) (hC' : IsNFoldSegal C')
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (kC' : ∀ K, SSet.KanComplex (C'.obj K)) {g : C ⟶ C'}
    (hg : ∀ K, IsWeakEquivalence (g.app K)) {x : C.Obj} {x' : C'.Obj}
    (hx : SSet.π₀.mk x' = SSet.π₀.mk (objMap g x)) (h : IsLoopingOf D C' x') :
    IsLoopingOf D C x := by
  obtain ⟨W, p, f, w, hw, kW, hp, hu, hf⟩ := h
  obtain ⟨P, p', q, v, hq, kP, hp', rfl, hv, -⟩ := exists_hom_of_isWeakEquivalence
    (isNFoldSegal_of_isWeakEquivalence_bar p kW hp) hC hC' kW kC kC' f hg hw hx
  exact ⟨P, p' ≫ p, q, v, hq, kP, fun K => (hp' K).comp (hp K), hu, hv.2 hf⟩

/-- **The looping relation depends on `C` only up to equivalence.** Let `g` be a levelwise weak
homotopy equivalence from `C` to `C'`, and let the image of the object `x` lie in the path component
of `x'`. Then `D` is the looping of `C` at `x` exactly when it is the looping of `C'` at `x'`. -/
theorem isLoopingOf_iff_of_isWeakEquivalence {D : EnMonoidalCategory.{u} k n}
    {C C' : NUpleSimplicialSpace.{u} (n + k)} (hC : IsNFoldSegal C) (hC' : IsNFoldSegal C')
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (kC' : ∀ K, SSet.KanComplex (C'.obj K)) {g : C ⟶ C'}
    (hg : ∀ K, IsWeakEquivalence (g.app K)) {x : C.Obj} {x' : C'.Obj}
    (hx : SSet.π₀.mk (objMap g x) = SSet.π₀.mk x') :
    IsLoopingOf D C x ↔ IsLoopingOf D C' x' := by
  refine ⟨fun h => ?_, fun h => isLoopingOf_of_isWeakEquivalence hC hC' kC kC' hg hx.symm h⟩
  have hid : ∀ {X : NUpleSimplicialSpace.{u} (n + k)} K, IsWeakEquivalence ((𝟙 X : X ⟶ X).app K) :=
    fun _ => isWeakEquivalence_id _
  have h' : IsLoopingOf D C' (objMap g x) := by
    obtain ⟨W, p, f, w, rfl, kW, hp, hu, hf⟩ := h
    have hW := isNFoldSegal_of_isWeakEquivalence_bar p kW hp
    have key := isDwyerKanEquivalence_iteratedLoopingMap_iff_of_levelwise k
      (Category.id_comp (f ≫ g)).symm hW hC hW hC' hid hg kW kC kW kC' (rfl : objMap f w = _)
      (rfl : objMap (f ≫ g) w = _) rfl rfl
    exact ⟨W, p, f ≫ g, w, rfl, kW, hp, hu, key.1 hf⟩
  exact isLoopingOf_of_isWeakEquivalence hC' hC' kC' kC' hid hx h'

/-- **The looping relation depends on `D` only up to equivalence.** Let `φ` be a levelwise weak
homotopy equivalence from the bar construction of `D` to that of `D'`, for `k = 0` one that carries
the unit to the unit. Then `D` is the looping of `C` at `x` exactly when `D'` is. -/
theorem isLoopingOf_iff_of_bar {D D' : EnMonoidalCategory.{u} k n}
    {C : NUpleSimplicialSpace.{u} (n + k)} (hC : IsNFoldSegal C)
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (φ : D.bar ⟶ D'.bar)
    (hφ : ∀ K, IsWeakEquivalence (φ.app K))
    (hu : ∀ hk : k = 0, objMap φ (D.unit hk) = D'.unit hk) {x : C.Obj} :
    IsLoopingOf D C x ↔ IsLoopingOf D' C x := by
  constructor
  · rintro ⟨W, p, f, w, hw, kW, hp, hd, hf⟩
    exact ⟨W, p ≫ φ, f, w, hw, kW, fun K => (hp K).comp (hφ K),
      fun hk => (hu hk).symm.trans (congrArg (objMap φ) (hd hk)), hf⟩
  · rintro ⟨W, p, f, w, rfl, kW, hp, hd, hf⟩
    have hW := isNFoldSegal_of_isWeakEquivalence_bar p kW hp
    obtain ⟨d, hd'⟩ := D.exists_obj_bar
    have hpath : SSet.π₀.mk (objMap p w) = SSet.π₀.mk (objMap φ d) := by
      rcases k with _ | k
      · rw [← hd rfl, ← hd' rfl, hu rfl]
      · exact (D'.isJConnected_bar 0 k.succ_pos).π₀_mk_eq (n := n + k) _ _
    obtain ⟨P, p', q, v, hq, kP, hp', rfl, -, hq'⟩ := exists_hom_of_isWeakEquivalence hW
      D.isNFoldSegal_bar D'.isNFoldSegal_bar kW (kanComplex_bar D) (kanComplex_bar D') p hφ rfl
      hpath
    have hP : IsNFoldSegal P := (isNFoldSegal_iff_of_levelwise p' kP kW hp').2 hW
    exact ⟨P, q, p' ≫ f, v, rfl, kP, fun K => hq' K (hp K), fun hk => (hd' hk).trans hq.symm,
      (isDwyerKanEquivalence_iteratedLoopingMap_iff_of_levelwise k (Category.comp_id (p' ≫ f)) hP hC
        hW hC hp' (fun _ => isWeakEquivalence_id _) kP kC kW kC rfl rfl rfl rfl).2 hf⟩

/-- Two maps from a simplicial set to a discrete one agree when they agree after a weak homotopy
equivalence. -/
theorem discrete_hom_ext_of_isWeakEquivalence {A B : SSet.{u}} {S : Type u} {p : A ⟶ B}
    (hp : IsWeakEquivalence p) {φ ψ : B ⟶ discrete.obj S} (h : p ≫ φ = p ≫ ψ) : φ = ψ := by
  refine discreteHomEquiv.injective (funext fun c => ?_)
  obtain ⟨a, rfl⟩ := hp.bijective_mapπ₀.2 c
  rw [← Function.comp_apply (f := discreteHomEquiv φ), ← discreteHomEquiv_comp, h,
    discreteHomEquiv_comp, Function.comp_apply]

/-- A map of diagrams to a diagram of discrete simplicial sets factors through every levelwise weak
homotopy equivalence out of its source. -/
theorem exists_comp_eq_of_discrete {J : Type*} [Category J] {W X : J ⥤ SSet.{u}} {T : J ⥤ Type u}
    {p : W ⟶ X} (hp : ∀ j, IsWeakEquivalence (p.app j)) (f : W ⟶ T ⋙ discrete) :
    ∃ f' : X ⟶ T ⋙ discrete, p ≫ f' = f := by
  let e (j : J) : SSet.π₀ (W.obj j) ≃ SSet.π₀ (X.obj j) :=
    Equiv.ofBijective _ (hp j).bijective_mapπ₀
  let f' (j : J) : X.obj j ⟶ discrete.obj (T.obj j) :=
    discreteHomEquiv.symm (discreteHomEquiv (S := T.obj j) (f.app j) ∘ (e j).symm)
  have hf' (j : J) : p.app j ≫ f' j = f.app j := by
    refine discreteHomEquiv.injective ?_
    rw [discreteHomEquiv_comp, Equiv.apply_symm_apply]
    exact funext fun c => congrArg (discreteHomEquiv (f.app j)) ((e j).symm_apply_apply c)
  refine ⟨{ app := f'
            naturality := fun i j φ => discrete_hom_ext_of_isWeakEquivalence (hp i) ?_ }, ?_⟩
  · calc p.app i ≫ X.map φ ≫ f' j = W.map φ ≫ f.app j := by
          rw [← Category.assoc, ← p.naturality, Category.assoc, hf']
      _ = p.app i ≫ f' i ≫ (T ⋙ discrete).map φ := by
          rw [f.naturality, ← Category.assoc, hf']
  · ext j : 2
    exact hf' j

/-- When the levels of `C` are discrete, the map of higher categories from the bar construction of
`D` to `C` may be taken as a map of simplicial spaces. -/
theorem isLoopingOf_iff_exists_hom_of_discrete {D : EnMonoidalCategory.{u} k n}
    {T : (Fin (n + k) → SimplexCategory)ᵒᵖ ⥤ Type u} (hC : IsNFoldSegal (T ⋙ discrete))
    (x : NUpleSimplicialSpace.Obj (T ⋙ discrete)) :
    IsLoopingOf D (T ⋙ discrete) x ↔ ∃ (f : D.bar ⟶ T ⋙ discrete) (d : D.bar.Obj)
      (h : objMap f d = x), (∀ hk : k = 0, D.unit hk = d) ∧
        IsDwyerKanEquivalence (iteratedLoopingMap k f h) := by
  refine ⟨?_, fun ⟨f, d, h, hu, hf⟩ => isLoopingOf_of_hom f d h hu hf⟩
  rintro ⟨W, p, f, w, rfl, kW, hp, hu, hf⟩
  obtain ⟨f', rfl⟩ := exists_comp_eq_of_discrete hp f
  have hW := isNFoldSegal_of_isWeakEquivalence_bar p kW hp
  have kC : ∀ K, SSet.KanComplex ((T ⋙ discrete).obj K) := fun K => discrete_kanComplex _
  exact ⟨f', objMap p w, rfl, hu, (isDwyerKanEquivalence_iteratedLoopingMap_iff_of_levelwise k
    (Category.comp_id (p ≫ f')) hW hC D.isNFoldSegal_bar hC hp (fun _ => isWeakEquivalence_id _) kW
    kC (kanComplex_bar D) kC rfl rfl rfl rfl).1 hf⟩

/-- A Dwyer–Kan equivalence reflects the condition on the morphisms of low degree. -/
theorem hasOnlyIdentitiesBelow_of_map :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} {f : X ⟶ Y},
      IsDwyerKanEquivalence f → IsNFoldSegal X → IsNFoldSegal Y → ∀ {x : X.Obj} {y : Y.Obj},
        objMap f x = y → HasOnlyIdentitiesBelow k Y y → HasOnlyIdentitiesBelow k X x
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, n, X, Y, f, hf, hX, hY, x, y, h, hy => by
    subst h
    exact ⟨fun a => IsDwyerKanEquivalence.isEquivalentObj_of_map_of_isNFoldSegal (n := n + k + 1) hf
      hX hY (hy.1 (objMap f a)), hasOnlyIdentitiesBelow_of_map k (hf.2 x x)
        (hX.homSpace (n := n + k) x x) (hY.homSpace (n := n + k) _ _)
        (objMap_homSpaceMap_idHom (n := n + k) f x) hy.2⟩

end ComplementaryLemmas
