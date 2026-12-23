import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes

/-!
# Families of unions of cubes and the little cubes

A family of `m` unions with `k i` cubes in the member `i` is `l` cubes with a map to `⟨m⟩` that
sends none of them to the base point, once the cubes are numbered by `e : (Σ i, Fin (k i)) ≃
Fin l`.  The rectilinear morphisms over a map `β` of pointed sets are then the morphisms of the
little cubes from `⟨l⟩` to `⟨l'⟩` that lie over `β`: this is the description of the symmetric
monoidal envelope by pairs of an object and an active map.

## Main definitions and results

* `FactorizationHomology.CubeObj.forget`: the morphism of little cubes of a morphism of families.
* `FactorizationHomology.CubeObj.forget_id`, `CubeObj.forget_comp`.
* `FactorizationHomology.CubeObj.exists_forget_homeomorph`.
* `FactorizationHomology.CubeObj.forgetRect` and its properties: the same on rectilinear morphisms.
-/

open CategoryTheory Simplicial Opposite Topology InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-! ### The coefficients of a rectilinear embedding of cubes in cubes -/

/-- The centre of the cube. -/
abbrev cubeCentre (n : ℕ) : Cube n := Cube.const 0 (by norm_num)

/-- The cube in which a rectilinear embedding puts the cube `a`. -/
def cubeIndex {k l : ℕ} (ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect})
    (a : Fin k) : Fin l :=
  (ε.1.map (a, cubeCentre n)).1

/-- The coefficients of a rectilinear embedding on the cube `a`: the end of its path at the
centre and the image of the centre. -/
def cubeCoeff {k l : ℕ} (ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect})
    (a : Fin k) : (Fin n → ℝ) × (Fin n → ℝ) :=
  ((ε.1.path ((a, cubeCentre n), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ => 1),
    (ε.1.map (a, cubeCentre n)).2.1)

theorem cubeData_eq {k l : ℕ} {ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect}}
    {a : Fin k} {a' : Fin l} {ρ : RectMap n}
    (h : ∀ y : Cube n, ε.1.map (a, y) = (a', ρ.apply y)) :
    cubeIndex ε a = a' ∧ cubeCoeff ε a = ρ.1 := by
  refine ⟨congrArg Prod.fst (h _), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · change (ε.1.path ((a, cubeCentre n), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ => 1) i = _
    rw [ε.2.2 a a' ρ h (cubeCentre n) 1]
    exact (RectMap.twist_apply_one ρ _ i).trans (mul_one _)
  · change (ε.1.map (a, cubeCentre n)).2.1 i = _
    rw [h]
    change ρ.scale i * 0 + ρ.shift i = _
    rw [mul_zero, zero_add]
    rfl

/-- The rectilinear map of a rectilinear embedding on the cube `a`. -/
def cubeMap {k l : ℕ} (ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect})
    (a : Fin k) : RectMap n :=
  ⟨cubeCoeff ε a, by
    obtain ⟨a', ρ, h⟩ := ε.2.1.exists_rectMap a
    exact (cubeData_eq h).2.symm ▸ ρ.2⟩

theorem cubeMap_eq {k l : ℕ} {ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect}}
    {a : Fin k} {a' : Fin l} {ρ : RectMap n}
    (h : ∀ y : Cube n, ε.1.map (a, y) = (a', ρ.apply y)) : cubeMap ε a = ρ :=
  Subtype.ext (cubeData_eq h).2

theorem map_eq_cubeMap {k l : ℕ} (ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect})
    (a : Fin k) (y : Cube n) : ε.1.map (a, y) = (cubeIndex ε a, (cubeMap ε a).apply y) := by
  obtain ⟨a', ρ, h⟩ := ε.2.1.exists_rectMap a
  rw [(cubeData_eq h).1, cubeMap_eq h, h y]

theorem continuous_cubeIndex {k l : ℕ} (a : Fin k) :
    Continuous fun ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect} =>
      cubeIndex ε a :=
  continuous_fst.comp ((continuous_eval_const _).comp
    ((Emb1.continuous_map _ _).comp continuous_subtype_val))

theorem continuous_cubeMap {k l : ℕ} (a : Fin k) :
    Continuous fun ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect} =>
      cubeMap ε a :=
  Continuous.subtype_mk
    ((((continuous_eval_const (fun _ : Fin n => (1 : ℝ))).comp (Units.continuous_val.comp
      ((continuous_eval_const _).comp (Emb1.continuous_path _ _)))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp
          ((continuous_eval_const _).comp (Emb1.continuous_map _ _))))).comp
      continuous_subtype_val) _

/-- The embedding of cubes in cubes given by rectilinear maps with disjoint images. -/
def ofCubeMaps {k l : ℕ} (c : Fin k → Fin l) (ρ : Fin k → RectMap n)
    (h : Function.Injective (rectMap c ρ)) :
    {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect} :=
  have hp : IsRectPair (rectMap c ρ) (rectPath ρ) :=
    isRectPair_iff.2 ⟨h, fun a => ⟨c a, ρ a, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
  ⟨⟨(rectMap c ρ, rectPath ρ), hp.isEmb1⟩, hp⟩

theorem continuous_ofCubeMaps {T : Type*} [TopologicalSpace T] {k l : ℕ}
    (c : T → Fin k → Fin l) (ρ : T → Fin k → RectMap n) (hc : ∀ a, Continuous fun t => c t a)
    (hρ : ∀ a, Continuous fun t => ρ t a) (h : ∀ t, Function.Injective (rectMap (c t) (ρ t))) :
    Continuous fun t => ofCubeMaps (c t) (ρ t) (h t) := by
  have h1 : Continuous fun q : T × Fin k => ρ q.1 q.2 :=
    continuous_prod_of_discrete_right.2 hρ
  have h2 : Continuous fun q : T × Fin k => c q.1 q.2 :=
    continuous_prod_of_discrete_right.2 hc
  refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h3 : Continuous fun q : T × (Fin k × Cube n) => (q.1, q.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact (h2.comp h3).prodMk (RectMap.continuous_apply_uncurry.comp
      ((h1.comp h3).prodMk (continuous_snd.comp continuous_snd)))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact RectMap.continuous_twist.comp
      ((h1.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

theorem ofCubeMaps_cubeMap {k l : ℕ}
    (ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect})
    (h : Function.Injective (rectMap (cubeIndex ε) (cubeMap ε))) :
    ofCubeMaps (cubeIndex ε) (cubeMap ε) h = ε :=
  Subtype.ext (Emb1.eq_of_isRect_of_map_eq (ofCubeMaps _ _ h).2 ε.2
    (ContinuousMap.ext fun p => (map_eq_cubeMap ε p.1 p.2).symm))

theorem cubeMap_comp {k l m : ℕ} (ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // ε.IsRect})
    (ε' : {ε : Emb1 (Sum.inl l : Piece n) (Sum.inl m) // ε.IsRect}) (hr : (ε'.1.comp ε.1).IsRect)
    (a : Fin k) :
    cubeIndex ⟨_, hr⟩ a = cubeIndex ε' (cubeIndex ε a) ∧
      cubeMap ⟨_, hr⟩ a = (cubeMap ε' (cubeIndex ε a)).comp (cubeMap ε a) := by
  have h : ∀ y : Cube n, (ε'.1.comp ε.1).map (a, y) = (cubeIndex ε' (cubeIndex ε a),
      ((cubeMap ε' (cubeIndex ε a)).comp (cubeMap ε a)).apply y) := fun y => by
    change ε'.1.map (ε.1.map (a, y)) = _
    rw [map_eq_cubeMap ε, map_eq_cubeMap ε', RectMap.apply_comp]
  exact ⟨(cubeData_eq (ε := ⟨_, hr⟩) h).1, cubeMap_eq h⟩

/-- Two rectilinear maps with disjoint little cubes have disjoint ranges. -/
theorem disjoint_range_apply {r r' : RectMap n}
    (h : Disjoint (rectHomeomorph n r).image (rectHomeomorph n r').image) :
    Disjoint (Set.range r.apply) (Set.range r'.apply) := by
  rw [image_rectHomeomorph, image_rectHomeomorph] at h
  exact (Set.disjoint_image_iff Subtype.val_injective).1 h

theorem rectHomeomorph_comp (r s : RectMap n) :
    rectHomeomorph n (r.comp s) = (rectHomeomorph n r).comp (rectHomeomorph n s) :=
  rfl

theorem rectHomeomorph_one : rectHomeomorph n RectMap.one = RectEmb.id n :=
  rfl

namespace CubeObj

variable {X Y Z : Families n} {l l' l'' : ℕ}

/-- What the morphism of little cubes of a component does to the cube `a` of the member. -/
def forgetSlot (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l') {i : Fin X.1}
    (a : Fin (X.2 i).down) (s : OperadicNerve.Fam.Component X Y i) : CubeFam.Slot n l' :=
  Sum.map id (fun p => (⟨e' ⟨p.1, cubeIndex p.2 a⟩, rectHomeomorph n (cubeMap p.2 a)⟩ :
    Σ _ : Fin l', RectEmb n)) s

theorem forgetSlot_eq_inr {e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l'} {i : Fin X.1}
    {a : Fin (X.2 i).down} {s : OperadicNerve.Fam.Component X Y i} {c : Fin l'} {r : RectEmb n}
    (h : forgetSlot e' a s = Sum.inr ⟨c, r⟩) :
    ∃ j f, s = Sum.inr ⟨j, f⟩ ∧ c = e' ⟨j, cubeIndex f a⟩ ∧
      r = rectHomeomorph n (cubeMap f a) := by
  rcases s with u | ⟨j, f⟩
  · exact (Sum.inl_ne_inr h).elim
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨j, f, rfl, h1.symm, (eq_of_heq h2).symm⟩

theorem isDisjoint_forget (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l)
    (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l') (F : X ⟶ Y) :
    CubeFam.Slot.IsDisjoint fun c : Fin l =>
      forgetSlot e' (e.symm c).2 (F.1 (e.symm c).1) := by
  intro c₁ c₂ c' r r' hne h h'
  obtain ⟨z₁, rfl⟩ := e.surjective c₁
  obtain ⟨z₂, rfl⟩ := e.surjective c₂
  have key : ∀ z, forgetSlot e' (e.symm (e z)).2 (F.1 (e.symm (e z)).1) =
      forgetSlot e' z.2 (F.1 z.1) := fun z => by rw [e.symm_apply_apply]
  replace h := (key z₁).symm.trans h
  replace h' := (key z₂).symm.trans h'
  obtain ⟨j, f, hf, hc, rfl⟩ := forgetSlot_eq_inr h
  obtain ⟨j', f', hf', hc', rfl⟩ := forgetSlot_eq_inr h'
  obtain ⟨hj, ha⟩ := Sigma.mk.inj (e'.injective (hc.symm.trans hc'))
  subst hj
  have ha' := eq_of_heq ha
  rw [image_rectHomeomorph, image_rectHomeomorph]
  refine (Set.disjoint_image_iff Subtype.val_injective).2 (Set.disjoint_left.2 ?_)
  rintro _ ⟨y, rfl⟩ ⟨y', hy'⟩
  have h1 : f.1.map (z₁.2, y) = f'.1.map (z₂.2, y') :=
    (map_eq_cubeMap f z₁.2 y).trans ((congrArg₂ Prod.mk ha' hy'.symm).trans
      (map_eq_cubeMap f' z₂.2 y').symm)
  obtain ⟨i₁, a₁⟩ := z₁
  obtain ⟨i₂, a₂⟩ := z₂
  by_cases hi : i₁ = i₂
  · subst hi
    obtain rfl : f = f' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hf.symm.trans hf'))).2
    exact hne (congrArg (fun a => e ⟨i₁, a⟩) (congrArg Prod.fst (f.1.injective_map h1)))
  · exact Set.disjoint_left.1 (F.2.2 i₁ i₂ j f f' hi hf hf') ⟨_, rfl⟩ ⟨_, h1.symm⟩

/-- The morphism of little cubes of a morphism of families of unions of cubes, the cubes being
numbered by `e` and `e'`: it forgets in which member the cubes lie. -/
def forget (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l)
    (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l') (F : X ⟶ Y) : CubeFam.Hom n l l' :=
  ⟨fun c => forgetSlot e' (e.symm c).2 (F.1 (e.symm c).1), isDisjoint_forget e e' F⟩

theorem forget_apply (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l)
    (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l') (F : X ⟶ Y)
    (z : Σ i : Fin X.1, Fin (X.2 i).down) :
    (forget e e' F).1 (e z) = forgetSlot e' z.2 (F.1 z.1) := by
  change forgetSlot e' (e.symm (e z)).2 (F.1 (e.symm (e z)).1) = _
  rw [e.symm_apply_apply]

/-- The morphism of little cubes of the identity is the identity. -/
theorem forget_id (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l) :
    forget e e (𝟙 X) = CubeFam.Hom.id n l := by
  refine Subtype.ext (funext fun c => ?_)
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective c
  rw [forget_apply]
  change Sum.inr _ = Sum.inr _
  have h : ∀ y : Cube n, (Emb1.id (Sum.inl (X.2 i).down : Piece n)).map (a, y) =
      (a, (RectMap.one : RectMap n).apply y) :=
    fun y => Prod.ext rfl (RectMap.apply_one y).symm
  have h1 := (cubeData_eq (ε := (𝟙 (X.2 i) : X.2 i ⟶ X.2 i)) h).1
  have h2 := cubeMap_eq (ε := (𝟙 (X.2 i) : X.2 i ⟶ X.2 i)) h
  exact congrArg Sum.inr (congrArg₂
    (fun (a' : Fin (X.2 i).down) (ρ : RectMap n) =>
      (⟨e ⟨i, a'⟩, rectHomeomorph n ρ⟩ : Σ _ : Fin l, RectEmb n)) h1 h2)

/-- The morphism of little cubes of a composite is the composite. -/
theorem forget_comp (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l)
    (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l')
    (e'' : (Σ j : Fin Z.1, Fin (Z.2 j).down) ≃ Fin l'') (F : X ⟶ Y) (G : Y ⟶ Z) :
    forget e e'' (F ≫ G) = (forget e e' F).comp (forget e' e'' G) := by
  refine Subtype.ext (funext fun c => ?_)
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective c
  change (forget e e'' (F ≫ G)).1 (e ⟨i, a⟩) =
    CubeFam.Slot.comp (forget e' e'' G).1 ((forget e e' F).1 (e ⟨i, a⟩))
  rw [forget_apply, forget_apply, OperadicNerve.Fam.comp_apply]
  rcases hF : F.1 i with u | ⟨j, f⟩
  · rfl
  rcases hG : G.1 j with u | ⟨q, g⟩
  · rw [OperadicNerve.Fam.compComponent_inr_of_eq_inl f hG]
    refine (CubeFam.Slot.comp_inr_inl _ _ _ (u := u) ?_).symm
    rw [forget_apply e' e'' G ⟨j, cubeIndex f a⟩, hG]
    rfl
  · rw [OperadicNerve.Fam.compComponent_inr_of_eq_inr f hG]
    refine Eq.trans ?_ (CubeFam.Slot.comp_inr_inr _ _ _
      (j' := e'' ⟨q, cubeIndex g (cubeIndex f a)⟩)
      (c' := rectHomeomorph n (cubeMap g (cubeIndex f a)))
      (by rw [forget_apply e' e'' G ⟨j, cubeIndex f a⟩, hG]; rfl)).symm
    obtain ⟨h1, h2⟩ := cubeMap_comp f g (f ≫ g).2 a
    exact congrArg Sum.inr ((congrArg₂
      (fun (a' : Fin (Z.2 q).down) (ρ : RectMap n) =>
        (⟨e'' ⟨q, a'⟩, rectHomeomorph n ρ⟩ : Σ _ : Fin l'', RectEmb n)) h1 h2).trans
      (congrArg (Sigma.mk _) (rectHomeomorph_comp _ _)))

/-- The morphism of little cubes lies over the index map. -/
theorem index_forget (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l)
    (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l') (F : X ⟶ Y) (c : Fin l) :
    ((forget e e' F).index c).map (fun c' => (e'.symm c').1) =
      OperadicNerve.Fam.Hom.index F (e.symm c).1 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective c
  rw [CubeFam.Hom.index, forget_apply, e.symm_apply_apply]
  change _ = Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i)
  rcases F.1 i with u | ⟨j, f⟩
  · rfl
  · change some (e'.symm (e' ⟨j, cubeIndex f a⟩)).1 = some j
    rw [e'.symm_apply_apply]

theorem continuous_forget (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l)
    (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l') : Continuous (forget e e') :=
  Continuous.subtype_mk (continuous_pi fun c =>
    (continuous_id.sumMap (continuous_sigma fun j => continuous_sigmaMk_prod
      ((continuous_of_discreteTopology (f := fun a' => e' ⟨j, a'⟩)).comp
        (continuous_cubeIndex _))
      ((rectHomeomorph n).continuous.comp (continuous_cubeMap _)))).comp
        ((continuous_apply _).comp continuous_subtype_val)) _
where
  continuous_sigmaMk_prod {T : Type} [TopologicalSpace T] {c : T → Fin l'} {r : T → RectEmb n}
      (hc : Continuous c) (hr : Continuous r) :
      Continuous fun t => (⟨c t, r t⟩ : Σ _ : Fin l', RectEmb n) := by
    have h : Continuous fun p : Fin l' × RectEmb n => (⟨p.1, p.2⟩ : Σ _ : Fin l', RectEmb n) :=
      continuous_prod_of_discrete_left.2 fun i =>
        continuous_sigmaMk (σ := fun _ : Fin l' => RectEmb n) (i := i)
    exact h.comp (hc.prodMk hr)

/-- The components over `β` that give the slots of a morphism of little cubes over `β`. -/
theorem exists_component (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l)
    (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l') (β : Fin X.1 → Option (Fin Y.1))
    (f : CubeFam.Hom n l l')
    (hf : ∀ c, (f.index c).map (fun c' => (e'.symm c').1) = β (e.symm c).1) (i : Fin X.1) :
    ∃ s : OperadicNerve.Fam.Component X Y i,
      Sum.elim (fun _ => none) (fun p => some p.1) s = β i ∧
        ∀ a, forgetSlot e' a s = f.1 (e ⟨i, a⟩) := by
  have hfi : ∀ a, (f.1 (e ⟨i, a⟩)).index.map (fun c' => (e'.symm c').1) = β i := fun a => by
    have h := hf (e ⟨i, a⟩)
    rwa [e.symm_apply_apply] at h
  rcases hβ : β i with _ | j
  · refine ⟨Sum.inl PUnit.unit, rfl, fun a => ?_⟩
    have h := hfi a
    rw [hβ] at h
    rcases hs : f.1 (e ⟨i, a⟩) with u | ⟨c, r⟩
    · rfl
    · rw [hs] at h
      exact (Option.some_ne_none _ h).elim
  have hex : ∀ a, ∃ (a' : Fin (Y.2 j).down) (r : RectEmb n),
      f.1 (e ⟨i, a⟩) = Sum.inr ⟨e' ⟨j, a'⟩, r⟩ := fun a => by
    have h := hfi a
    rw [hβ] at h
    rcases hs : f.1 (e ⟨i, a⟩) with u | ⟨c, r⟩
    · rw [hs] at h
      exact (Option.some_ne_none _ h.symm).elim
    · rw [hs] at h
      obtain ⟨⟨j', a'⟩, rfl⟩ := e'.surjective c
      have h' : (e'.symm (e' ⟨j', a'⟩)).1 = j := Option.some_injective _ h
      rw [e'.symm_apply_apply] at h'
      subst h'
      exact ⟨a', r, rfl⟩
  choose c r hr using hex
  have hinj : Function.Injective (rectMap c fun a => (rectHomeomorph n).symm (r a)) := by
    rintro ⟨a, y⟩ ⟨a', y'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    by_cases ha : a = a'
    · subst ha
      exact congrArg (Prod.mk a) (RectMap.apply_injective _ h2)
    · have hne : e ⟨i, a⟩ ≠ e ⟨i, a'⟩ := fun h' =>
        ha (eq_of_heq (Sigma.mk.inj (e.injective h')).2)
      have hd := disjoint_range_apply (r := (rectHomeomorph n).symm (r a))
        (r' := (rectHomeomorph n).symm (r a')) (by
          rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
          exact f.2 _ _ (e' ⟨j, c a⟩) (r a) (r a') hne (hr a)
            ((hr a').trans (by rw [show c a = c a' from h1])))
      exact (Set.disjoint_left.1 hd ⟨y, rfl⟩ ⟨y', h2.symm⟩).elim
  refine ⟨Sum.inr ⟨j, ofCubeMaps c _ hinj⟩, rfl, fun a => ?_⟩
  have h : ∀ y : Cube n, (ofCubeMaps c _ hinj).1.map (a, y) =
      (c a, ((rectHomeomorph n).symm (r a)).apply y) := fun _ => rfl
  rw [hr a]
  exact congrArg Sum.inr ((congrArg₂
    (fun (a' : Fin (Y.2 j).down) (ρ : RectMap n) =>
      (⟨e' ⟨j, a'⟩, rectHomeomorph n ρ⟩ : Σ _ : Fin l', RectEmb n))
    (cubeData_eq h).1 (cubeMap_eq h)).trans
      (congrArg (Sigma.mk _) ((rectHomeomorph n).apply_symm_apply _)))

/-- A component is determined by its index and by what it does to the cubes. -/
theorem component_ext {e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l'} {i : Fin X.1}
    {s t : OperadicNerve.Fam.Component X Y i}
    (h : Sum.elim (fun _ => none) (fun p => some p.1) s =
      Sum.elim (fun _ => none) (fun p => some p.1) t)
    (ha : ∀ a, forgetSlot e' a s = forgetSlot e' a t) : s = t := by
  rcases s with ⟨⟩ | ⟨j, f⟩ <;> rcases t with ⟨⟩ | ⟨j', f'⟩
  · rfl
  · exact (Option.some_ne_none _ h.symm).elim
  · exact (Option.some_ne_none _ h).elim
  obtain rfl : j = j' := Option.some_injective _ h
  refine congrArg (fun g : X.2 i ⟶ Y.2 j => (Sum.inr ⟨j, g⟩ : OperadicNerve.Fam.Component X Y i))
    (Subtype.ext (Emb1.eq_of_isRect_of_map_eq f.2 f'.2 (ContinuousMap.ext fun p => ?_)))
  obtain ⟨a, y⟩ := p
  obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj (ha a))
  exact (map_eq_cubeMap f a y).trans ((congrArg₂
    (fun (a' : Fin (Y.2 j).down) (ρ : RectMap n) => (a', ρ.apply y))
    (eq_of_heq (Sigma.mk.inj (e'.injective h1)).2)
    ((rectHomeomorph n).injective (eq_of_heq h2))).trans (map_eq_cubeMap f' a y).symm)

/-- Over every map of pointed sets, forgetting the members is a homeomorphism onto the morphisms
of little cubes over this map. -/
theorem exists_forget_homeomorph (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l)
    (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l') (β : Fin X.1 → Option (Fin Y.1)) :
    ∃ φ : {F : X ⟶ Y // OperadicNerve.Fam.Hom.index F = β} ≃ₜ
        {f : CubeFam.Hom n l l' //
          ∀ c, (f.index c).map (fun c' => (e'.symm c').1) = β (e.symm c).1},
      ∀ F, (φ F).1 = forget e e' F.1 := by
  let T := {f : CubeFam.Hom n l l' //
    ∀ c, (f.index c).map (fun c' => (e'.symm c').1) = β (e.symm c).1}
  choose s hsi hsa using fun f : T => exists_component e e' β f.1 f.2
  have hdis : ∀ f : T, OperadicNerve.Fam.IsHom (X := X) (Y := Y) (s f) := fun f =>
    ⟨fun i j g _ => g.1.injective_map, fun i i' j g g' hne h h' => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨⟨a, y⟩, rfl⟩ ⟨⟨a', y'⟩, hy⟩
      have hy' : (cubeIndex g' a', (cubeMap g' a').apply y') =
          (cubeIndex g a, (cubeMap g a).apply y) :=
        (map_eq_cubeMap g' a' y').symm.trans (hy.trans (map_eq_cubeMap g a y))
      obtain ⟨h1, h2⟩ := Prod.mk.inj hy'
      have k1 := hsa f i a
      have k2 := hsa f i' a'
      rw [h] at k1
      rw [h'] at k2
      refine Set.disjoint_left.1 (disjoint_range_apply (f.1.2 (e ⟨i, a⟩) (e ⟨i', a'⟩)
        (e' ⟨j, cubeIndex g a⟩) _ _
        (fun h'' => hne (congrArg Sigma.fst (e.injective h''))) k1.symm (k2.symm.trans ?_)))
        ⟨y, rfl⟩ ⟨y', h2⟩
      exact congrArg (fun a'' => (Sum.inr ⟨e' ⟨j, a''⟩, rectHomeomorph n (cubeMap g' a')⟩ :
        CubeFam.Slot n l')) h1⟩
  let inv : T → {F : X ⟶ Y // OperadicNerve.Fam.Hom.index F = β} := fun f =>
    ⟨⟨s f, hdis f⟩, funext (hsi f)⟩
  have hinv : Continuous inv := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    rcases hβ : β i with _ | j
    · refine (continuous_const (y := (Sum.inl PUnit.unit :
        OperadicNerve.Fam.Component X Y i))).congr fun f => ?_
      rcases hs : s f i with ⟨⟩ | p
      · rfl
      · have h := hsi f i
        rw [hs, hβ] at h
        exact (Option.some_ne_none _ h).elim
    have hs : ∀ f, ∃ g : X.2 i ⟶ Y.2 j, s f i = Sum.inr ⟨j, g⟩ := fun f => by
      have h := hsi f i
      rw [hβ] at h
      rcases hs : s f i with ⟨⟩ | ⟨j', g⟩
      · rw [hs] at h
        exact (Option.some_ne_none _ h.symm).elim
      · rw [hs] at h
        obtain rfl : j' = j := Option.some_injective _ h
        exact ⟨g, rfl⟩
    choose g hg using hs
    have hslot : ∀ a, Continuous fun f : T => f.1.1 (e ⟨i, a⟩) := fun a =>
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hga : ∀ (f : T) a, f.1.1 (e ⟨i, a⟩) =
        Sum.inr ⟨e' ⟨j, cubeIndex (g f) a⟩, rectHomeomorph n (cubeMap (g f) a)⟩ := fun f a => by
      rw [← hsa f i a, hg f]
      rfl
    have hc : ∀ a, Continuous fun f => cubeIndex (g f) a := fun a => by
      let _ : TopologicalSpace (Option (Fin l')) := ⊥
      have : DiscreteTopology (Option (Fin l')) := ⟨rfl⟩
      have h1 : Continuous fun f : T => (f.1.1 (e ⟨i, a⟩)).index :=
        (Continuous.sumElim (f := fun _ : PUnit.{1} => (none : Option (Fin l')))
          (g := fun p : Σ _ : Fin l', RectEmb n => some p.1) continuous_const
          (continuous_sigma fun j' => (continuous_const :
            Continuous fun _ : RectEmb n => (some j' : Option (Fin l'))))).comp (hslot a)
      have h2 : Continuous fun f : T => (some (e' ⟨j, cubeIndex (g f) a⟩) : Option (Fin l')) :=
        h1.congr fun f => congrArg CubeFam.Slot.index (hga f a)
      refine IsLocallyConstant.continuous (IsLocallyConstant.desc _
        (fun a' => some (e' ⟨j, a'⟩)) ((IsLocallyConstant.iff_continuous _).2 h2)
        fun x y hxy => ?_)
      exact eq_of_heq (Sigma.mk.inj (e'.injective (Option.some_injective _ hxy))).2
    have hm : ∀ a, Continuous fun f => cubeMap (g f) a := fun a => by
      have h1 : Continuous (Sum.elim (fun _ : PUnit.{1} => RectEmb.id n)
          fun p : Σ _ : Fin l', RectEmb n => p.2) :=
        continuous_const.sumElim (continuous_sigma fun _ => continuous_id)
      refine ((rectHomeomorph n).symm.continuous.comp (h1.comp (hslot a))).congr fun f => ?_
      change (rectHomeomorph n).symm (Sum.elim _ _ (f.1.1 (e ⟨i, a⟩))) = _
      rw [hga f a]
      exact (rectHomeomorph n).symm_apply_apply _
    have hinj : ∀ f, Function.Injective (rectMap (cubeIndex (g f)) (cubeMap (g f))) := fun f => by
      intro p q h
      exact (g f).1.injective_map ((map_eq_cubeMap (g f) p.1 p.2).trans
        (h.trans (map_eq_cubeMap (g f) q.1 q.2).symm))
    have hgc : Continuous g :=
      (continuous_ofCubeMaps _ _ hc hm hinj).congr fun f => ofCubeMaps_cubeMap (g f) (hinj f)
    exact (((continuous_inr (X := PUnit.{1})).comp
      ((continuous_sigmaMk (σ := fun j' => X.2 i ⟶ Y.2 j') (i := j)).comp hgc))).congr
        fun f => (hg f).symm
  refine ⟨{
    toFun := fun F => ⟨forget e e' F.1, fun c =>
      (index_forget e e' F.1 c).trans (congrFun F.2 _)⟩
    invFun := inv
    left_inv := fun F => Subtype.ext (Subtype.ext (funext fun i => component_ext
      ((hsi _ i).trans (congrFun F.2 i).symm) fun a =>
        (hsa _ i a).trans (forget_apply e e' F.1 ⟨i, a⟩)))
    right_inv := fun f => Subtype.ext (Subtype.ext (funext fun c => ?_))
    continuous_toFun := ((continuous_forget e e').comp continuous_subtype_val).subtype_mk _
    continuous_invFun := hinv }, fun _ => rfl⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective c
  exact (forget_apply e e' (inv f).1 ⟨i, a⟩).trans (hsa f i a)

/-! ### In terms of the families of unions of cubes -/

section Rect

variable {m m' m'' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ} {k'' : Fin m'' → ℕ}

/-- The family of unions of `k i` cubes. -/
abbrev family (k : Fin m → ℕ) : Families n :=
  ⟨m, fun i => ⟨k i⟩⟩

/-- The morphism of little cubes of a rectilinear morphism of families of unions of cubes, the
cubes being numbered by `e` and `e'`. -/
def forgetRect (e : (Σ i, Fin (k i)) ≃ Fin l) (e' : (Σ j, Fin (k' j)) ≃ Fin l')
    (g : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k') : CubeFam.Hom n l l' :=
  forget (X := family k) (Y := family k') e e' ((homHomeomorph (family k) (family k')).symm g)

/-- The morphism of little cubes of the identity is the identity. -/
theorem forgetRect_id (e : (Σ i, Fin (k i)) ≃ Fin l) :
    forgetRect e e (𝟙 (RectFam.cubes.{1} (n := n) k)) = CubeFam.Hom.id n l :=
  (congrArg (forget (X := family k) (Y := family k) e e)
    ((homHomeomorph (family k) (family k)).symm_apply_apply (𝟙 _))).trans
      (forget_id (X := family k) e)

/-- The morphism of little cubes of a composite is the composite. -/
theorem forgetRect_comp (e : (Σ i, Fin (k i)) ≃ Fin l) (e' : (Σ j, Fin (k' j)) ≃ Fin l')
    (e'' : (Σ j, Fin (k'' j)) ≃ Fin l'') (g : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k')
    (h : RectFam.cubes.{1} (n := n) k' ⟶ RectFam.cubes k'') :
    forgetRect e e'' (g ≫ h) = (forgetRect e e' g).comp (forgetRect e' e'' h) := by
  refine (congrArg (forget (X := family k) (Y := family k'') e e'') ?_).trans
    (forget_comp (X := family k) (Y := family k') (Z := family k'') e e' e'' _ _)
  refine (homHomeomorph (family k) (family k'')).injective ?_
  refine ((homHomeomorph (family k) (family k'')).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (toRectHom_comp _ _).symm
  exact (congrArg₂ (fun (a : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k')
      (b : RectFam.cubes.{1} (n := n) k' ⟶ RectFam.cubes k'') => a ≫ b)
    ((homHomeomorph (family k) (family k')).apply_symm_apply g)
    ((homHomeomorph (family k') (family k'')).apply_symm_apply h)).symm

/-- Over every map of pointed sets the rectilinear morphisms of families are the morphisms of
little cubes over this map. -/
theorem exists_forgetRect_homeomorph (e : (Σ i, Fin (k i)) ≃ Fin l)
    (e' : (Σ j, Fin (k' j)) ≃ Fin l') (β : Fin m → Option (Fin m')) :
    ∃ φ : {g : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k' // FrFam.Hom.index g.1 = β} ≃ₜ
        {f : CubeFam.Hom n l l' //
          ∀ c, (f.index c).map (fun c' => (e'.symm c').1) = β (e.symm c).1},
      ∀ g, (φ g).1 = forgetRect e e' g.1 := by
  obtain ⟨φ, hφ⟩ := exists_forget_homeomorph (X := family k) (Y := family k') (n := n) e e' β
  let h := homHomeomorph (n := n) (family k) (family k')
  have hidx : ∀ g, OperadicNerve.Fam.Hom.index (h.symm g) = β ↔ FrFam.Hom.index g.1 = β :=
    fun g => by
      obtain ⟨F, rfl⟩ := h.surjective g
      rw [h.symm_apply_apply]
      exact Eq.congr_left (index_toRectHom F).symm
  let ψ : {g : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k' // FrFam.Hom.index g.1 = β} ≃ₜ
      {F : family (n := n) k ⟶ family k' // OperadicNerve.Fam.Hom.index F = β} :=
    h.symm.subtype fun g => (hidx g).symm
  exact ⟨ψ.trans φ, fun g => hφ _⟩

/-- What the morphism of little cubes does to a cube: the cube goes to the cube in which it
lands, by the rectilinear map that the morphism is on it. -/
theorem forgetRect_apply (e : (Σ i, Fin (k i)) ≃ Fin l) (e' : (Σ j, Fin (k' j)) ≃ Fin l')
    (g : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k') (i : Fin m) (a : Fin (k i))
    {j : Fin m'} {ε : Emb1 (Sum.inl (k i) : Piece n) (Sum.inl (k' j))}
    (hg : g.1.1 i = Sum.inr ⟨j, ε⟩) {a' : Fin (k' j)} {ρ : RectMap n}
    (hε : ∀ y : Cube n, ε.map (a, y) = (a', ρ.apply y)) :
    (forgetRect e e' g).1 (e ⟨i, a⟩) = Sum.inr ⟨e' ⟨j, a'⟩, rectHomeomorph n ρ⟩ := by
  have hr : ε.IsRect := by
    have h := g.2 i
    rw [hg] at h
    exact h
  have hi : ofSlot (X := family k) (Y := family k') ⟨g.1.1 i, g.2 i⟩ =
      (Sum.inr ⟨j, ⟨ε, hr⟩⟩ : OperadicNerve.Fam.Component (family k) (family k') i) :=
    congrArg (ofSlot (X := family k) (Y := family k'))
      (Subtype.ext hg : (⟨g.1.1 i, g.2 i⟩ : {s : FrFam.Slot (Sum.inl (k i) : Piece n)
        (RectFam.cubes.{1} (n := n) k').1 // s.IsRect}) = ⟨Sum.inr ⟨j, ε⟩, hr⟩)
  refine (forget_apply (X := family k) (Y := family k') e e' _ ⟨i, a⟩).trans
    ((congrArg (forgetSlot e' a) hi).trans ?_)
  exact congrArg Sum.inr (congrArg₂ (fun (b : Fin (k' j)) (σ : RectMap n) =>
    (⟨e' ⟨j, b⟩, rectHomeomorph n σ⟩ : Σ _ : Fin l', RectEmb n))
    (cubeData_eq (ε := ⟨ε, hr⟩) hε).1 (cubeMap_eq (ε := ⟨ε, hr⟩) hε))

end Rect

end CubeObj

end FactorizationHomology
