import Canon.Lemmas.FactorizationHomology.Properties.Exact

/-!
# Maps from cubes into disjoint unions

A connected family of embeddings of one cube in a union of pieces lies in one of the parts.  So
composition with an exact morphism that forgets no member is bijective on continuous families,
over a connected space, of morphisms out of a family of single cubes.

## Main results

* `FactorizationHomology.FrFam.Hom.IsExact.bijective_comp`.
-/

universe w

open CategoryTheory Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

instance : PreconnectedSpace (Cube n) := by
  refine isPreconnected_iff_preconnectedSpace.1 (Convex.isPreconnected ?_)
  have : (Cube n : Set (Fin n → ℝ)) = Set.univ.pi fun _ => Set.Ioo (-1) 1 := by
    ext y
    exact ⟨fun h i _ => abs_lt.1 (h i), fun h i => abs_lt.2 (h i trivial)⟩
  rw [this]
  exact convex_pi fun i _ => convex_Ioo _ _

namespace Emb1

variable {P' P Q : Piece n} (e : Emb1 P Q)

/-- The inverse of an embedding on its image, applied to the points of an embedding with
values there. -/
def liftMap (x : Emb1 P' Q) (hr : Set.range x.map ⊆ Set.range e.map) : C(P'.pts, P.pts) :=
  ⟨fun p => e.isOpenEmbedding_map.isEmbedding.toHomeomorph.symm ⟨x.map p, hr ⟨p, rfl⟩⟩,
    e.isOpenEmbedding_map.isEmbedding.toHomeomorph.symm.continuous.comp
      (x.map.continuous.subtype_mk _)⟩

theorem map_liftMap (x : Emb1 P' Q) (hr : Set.range x.map ⊆ Set.range e.map) (p : P'.pts) :
    e.map (liftMap e x hr p) = x.map p :=
  congrArg Subtype.val
    (e.isOpenEmbedding_map.isEmbedding.toHomeomorph.apply_symm_apply ⟨x.map p, hr ⟨p, rfl⟩⟩)

/-- The paths of an embedding seen in the source of another embedding. -/
def liftPath (x : Emb1 P' Q) (hr : Set.range x.map ⊆ Set.range e.map) : C(P'.pts × I, GLn n) :=
  ⟨fun q => (e.path (liftMap e x hr q.1, q.2))⁻¹ * x.path q,
    ((e.path.continuous.comp (((liftMap e x hr).continuous.comp continuous_fst).prodMk
      continuous_snd)).inv).mul x.path.continuous⟩

variable {e}

theorem isEmb1_lift (he : e.HasSmoothInverse) (x : Emb1 P' Q)
    (hr : Set.range x.map ⊆ Set.range e.map) :
    IsEmb1 P' P (liftMap e x hr) (liftPath e x hr) := by
  refine ⟨?_, fun p => ?_, fun r U f g hU hf hg => ?_⟩
  · refine IsOpenEmbedding.of_comp _ e.isOpenEmbedding_map ?_
    exact (funext (map_liftMap e x hr) : e.map ∘ liftMap e x hr = x.map) ▸ x.isOpenEmbedding_map
  · change (e.path (_, 0))⁻¹ * x.path (p, 0) = 1
    rw [(show e.path (_, 0) = 1 from e.2.2.1 _), (show x.path (p, 0) = 1 from x.2.2.1 p), inv_one,
      mul_one]
  · obtain ⟨s, f', hf', H⟩ := x.2.2.2 r U f g hU hf hg
    obtain ⟨h, t, f'', hf'', K⟩ := he s U f' (fun y => x.map (g y)) hU hf' (fun y => (H y).1)
      fun y => hr ⟨g y, rfl⟩
    refine ⟨t, f'', hf'', fun y => ?_⟩
    have hh : h y = liftMap e x hr (g y) :=
      e.injective_map ((K y).1.trans (map_liftMap e x hr (g y)).symm)
    obtain ⟨-, hK, hgraph⟩ := K y
    refine ⟨hh ▸ hK, fun v w hw => ?_⟩
    have h2 := hgraph v _ ((H y).2 v w hw)
    rw [hh] at h2
    exact h2

/-- An embedding with values in the image of an embedding with a smooth inverse, as an embedding
in its source. -/
def lift (he : e.HasSmoothInverse) (x : Emb1 P' Q) (hr : Set.range x.map ⊆ Set.range e.map) :
    Emb1 P' P :=
  ⟨(liftMap e x hr, liftPath e x hr), isEmb1_lift he x hr⟩

theorem comp_lift (he : e.HasSmoothInverse) (x : Emb1 P' Q)
    (hr : Set.range x.map ⊆ Set.range e.map) : e.comp (lift he x hr) = x :=
  ext (ContinuousMap.ext (map_liftMap e x hr)) (ContinuousMap.ext fun q => by
    obtain ⟨p, t⟩ := q
    rw [comp_path_apply]
    exact mul_inv_cancel_left _ _)

/-- Lifts are unique: composition with an embedding is injective. -/
theorem comp_left_injective (e : Emb1 P Q) {y y' : Emb1 P' P} (h : e.comp y = e.comp y') :
    y = y' := by
  have hm : y.map = y'.map := ContinuousMap.ext fun p =>
    e.injective_map (DFunLike.congr_fun (congrArg Emb1.map h) p)
  refine ext hm (ContinuousMap.ext fun q => ?_)
  obtain ⟨p, t⟩ := q
  have h1 := DFunLike.congr_fun (congrArg Emb1.path h) (p, t)
  rw [comp_path_apply, comp_path_apply, hm] at h1
  exact mul_left_cancel h1

theorem continuous_lift (he : e.HasSmoothInverse) {T : Type*} [TopologicalSpace T]
    (x : T → Emb1 P' Q) (hx : Continuous x)
    (hr : ∀ t, Set.range (x t).map ⊆ Set.range e.map) :
    Continuous fun t => lift he (x t) (hr t) := by
  have hm : Continuous fun q : T × P'.pts => liftMap e (x q.1) (hr q.1) q.2 :=
    e.isOpenEmbedding_map.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_eval.comp ((((Emb1.continuous_map _ _).comp hx).comp continuous_fst).prodMk
        continuous_snd)).subtype_mk fun q => hr q.1 ⟨q.2, rfl⟩)
  refine Continuous.subtype_mk (Continuous.prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ hm)
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
  exact ((e.path.continuous.comp ((hm.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))).inv).mul
      (continuous_eval.comp ((((Emb1.continuous_path _ _).comp hx).comp continuous_fst).prodMk
        continuous_snd))

variable {ι : Type*} {P : ι → Piece n} {e : ∀ i, Emb1 (P i) Q}

/-- A connected family of embeddings of a connected piece in a union lies in one part. -/
theorem IsUnion.exists_range_subset (he : IsUnion e) {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] [Nonempty T] [PreconnectedSpace P'.pts] [Nonempty P'.pts]
    (x : T → Emb1 P' Q) (hx : Continuous x) :
    ∃ i, ∀ t, Set.range (x t).map ⊆ Set.range (e i).map := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let F : T × P'.pts → ι := fun q => (he.homeomorph.symm ((x q.1).map q.2)).1
  have hF : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_continuous F).2 ((continuous_sigma (f := fun z :
      Σ i, (P i).pts => z.1) fun i => continuous_const).comp
      (he.homeomorph.symm.continuous.comp ?_))
    exact continuous_eval.comp ((((Emb1.continuous_map _ _).comp hx).comp continuous_fst).prodMk
      continuous_snd)
  obtain ⟨q₀⟩ : Nonempty (T × P'.pts) := inferInstance
  refine ⟨F q₀, fun t => ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [← hF.apply_eq_of_preconnectedSpace (t, p) q₀]
  exact ⟨_, he.homeomorph.apply_symm_apply ((x t).map p)⟩

end Emb1

namespace FrFam

variable {A X Y : FrFam.{w} n} {f : X ⟶ Y}

theorem nonempty_pts_of_eq_cube {P : Piece n} (h : P = Sum.inl 1) : Nonempty P.pts := by
  subst h
  exact ⟨(0, ⟨0, fun i => by simp⟩)⟩

theorem preconnectedSpace_pts_of_eq_cube {P : Piece n} (h : P = Sum.inl 1) :
    PreconnectedSpace P.pts := by
  subst h
  exact inferInstanceAs (PreconnectedSpace (Fin 1 × Cube n))

/-- Composition with an exact morphism that forgets no member is bijective on connected families
of morphisms out of a family of single cubes. -/
theorem Hom.IsExact.bijective_comp (hf : Hom.IsExact f) (hne : ∀ i, Hom.index f i ≠ none)
    (hA : ∀ a, A.piece a = Sum.inl 1) {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [Nonempty T] :
    Function.Bijective fun x : C(T, A ⟶ X) =>
      (⟨fun t => x t ≫ f, (FrFam.continuous_comp _ _ _).comp
        (x.continuous.prodMk continuous_const)⟩ : C(T, A ⟶ Y)) := by
  have hidx : ∀ {Z : FrFam.{w} n} (x : C(T, A ⟶ Z)) (a : Fin A.card) (t t' : T),
      Hom.index (x t) a = Hom.index (x t') a := fun x a t t' =>
    congrFun (((isLocallyConstant_hom_index A _).comp_continuous
      x.continuous).apply_eq_of_preconnectedSpace t t') a
  refine ⟨fun x x' h => ContinuousMap.ext fun t => Subtype.ext (funext fun a => ?_), fun y => ?_⟩
  · have h1 : Slot.comp f.1 ((x t).1 a) = Slot.comp f.1 ((x' t).1 a) :=
      congrArg (fun z : C(T, A ⟶ Y) => (z t).1 a) h
    have := nonempty_pts_of_eq_cube (hA a)
    rcases hx : Hom.index (x t) a with _ | i <;> rcases hx' : Hom.index (x' t) a with _ | i'
    · rw [Hom.eq_inl_of_index _ hx, Hom.eq_inl_of_index _ hx']
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hne i')
      rw [Hom.eq_inl_of_index _ hx, Hom.emb_spec _ hx', Slot.comp_inl,
        Slot.comp_inr_inr f.1 i' _ (Hom.emb_spec f hj)] at h1
      exact (Sum.inl_ne_inr h1).elim
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hne i)
      rw [Hom.eq_inl_of_index _ hx', Hom.emb_spec _ hx, Slot.comp_inl,
        Slot.comp_inr_inr f.1 i _ (Hom.emb_spec f hj)] at h1
      exact (Sum.inr_ne_inl h1).elim
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hne i)
      obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (hne i')
      rw [Hom.emb_spec _ hx, Hom.emb_spec _ hx', Slot.comp_inr_inr f.1 i _ (Hom.emb_spec f hj),
        Slot.comp_inr_inr f.1 i' _ (Hom.emb_spec f hj')] at h1
      obtain ⟨hjj, he⟩ := Sigma.mk.inj (Sum.inr.inj h1)
      subst hjj
      have he' := eq_of_heq he
      obtain rfl : i = i' := by
        by_contra hii
        obtain ⟨p⟩ := this
        exact Set.disjoint_left.1 (Hom.disjoint_emb f (j := j) ⟨i, hj⟩ ⟨i', hj'⟩
          fun h => hii (congrArg Subtype.val h)) ⟨_, rfl⟩
            ⟨_, (DFunLike.congr_fun (congrArg Emb1.map he') p).symm⟩
      rw [Hom.emb_spec _ hx, Hom.emb_spec _ hx', Emb1.comp_left_injective _ he']
  · obtain ⟨t₀⟩ : Nonempty T := inferInstance
    let o : Fin A.card → Option (Fin Y.card) := fun a => Hom.index (y t₀) a
    have ho : ∀ a t, Hom.index (y t) a = o a := fun a t => hidx y a t t₀
    have hex : ∀ a, ∀ j, o a = some j → ∃ i : {i // Hom.index f i = some j},
        ∃ L : T → Emb1 (A.piece a) (X.piece i.1), Continuous L ∧
          ∀ t, (y t).1 a = Sum.inr ⟨j, (Hom.emb f i.2).comp (L t)⟩ := by
      intro a j hj
      have := nonempty_pts_of_eq_cube (hA a)
      have := preconnectedSpace_pts_of_eq_cube (hA a)
      have hyc := continuous_emb y.continuous fun t => (ho a t).trans hj
      obtain ⟨i, hi⟩ := (hf j).exists_range_subset _ hyc
      refine ⟨i, fun t => Emb1.lift ((hf j).hasSmoothInverse i) _ (hi t),
        Emb1.continuous_lift _ _ hyc hi, fun t => ?_⟩
      rw [Emb1.comp_lift]
      exact Hom.emb_spec (y t) _
    choose Ix L hLc hL using hex
    let α : Fin A.card → Option (Fin X.card) := fun a =>
      if h : ∃ j, o a = some j then some (Ix a h.choose h.choose_spec).1 else none
    have hα : ∀ a i, α a = some i → ∃ j h, (Ix a j h).1 = i := fun a i h => by
      by_cases hh : ∃ j, o a = some j
      · simp only [α, dif_pos hh, Option.some.injEq] at h
        exact ⟨_, _, h⟩
      · simp only [α, dif_neg hh] at h
        exact (Option.some_ne_none _ h.symm).elim
    choose J hJ hJI using hα
    let E : T → ∀ a i, α a = some i → Emb1 (A.piece a) (X.piece i) := fun t a i h =>
      (hJI a i h) ▸ L a (J a i h) (hJ a i h) t
    have hE : ∀ t a i (h : α a = some i) j (hj : o a = some j),
        ∃ hi : Hom.index f i = some j, (y t).1 a = Sum.inr ⟨j, (Hom.emb f hi).comp (E t a i h)⟩ := by
      intro t a i h j hj
      obtain rfl : J a i h = j := Option.some_injective _ ((hJ a i h).symm.trans hj)
      have key : ∀ (i' : Fin X.card) (e : (Ix a (J a i h) hj).1 = i'),
          ∃ hi : Hom.index f i' = some (J a i h),
            (y t).1 a = Sum.inr ⟨J a i h, (Hom.emb f hi).comp (e ▸ L a (J a i h) hj t)⟩ := by
        rintro _ rfl
        exact ⟨(Ix a (J a i h) hj).2, hL a (J a i h) hj t⟩
      exact key i (hJI a i h)
    choose x hxi hxe using fun t => exists_hom_of_emb (X := A) (Y := X) α (E t)
      fun a a' i h h' hne' => by
        obtain ⟨hi, hy⟩ := hE t a i h _ (hJ a i h)
        have hjj : o a' = some (J a i h) := by
          obtain ⟨hi', -⟩ := hE t a' i h' _ (hJ a' i h')
          rw [hJ a' i h', ← Option.some_injective _ (hi.symm.trans hi')]
        obtain ⟨_, hy'⟩ := hE t a' i h' _ hjj
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
        exact Set.disjoint_left.1 ((y t).2 a a' _ _ _ hne' hy hy') ⟨p, rfl⟩
          ⟨p', congrArg (Hom.emb f hi).map hp⟩
    have hxc : Continuous x := Continuous.subtype_mk (continuous_pi fun a => by
      rcases h : α a with _ | i
      · exact (continuous_const (y := (Sum.inl PUnit.unit : Slot (A.piece a) X))).congr fun t =>
          (Hom.eq_inl_of_index (x t) (by rw [hxi]; exact h)).symm
      · have hEc : Continuous fun t => E t a i h := by
          have key : ∀ (i' : Fin X.card) (e : (Ix a (J a i h) (hJ a i h)).1 = i'),
              Continuous fun t => (e ▸ L a (J a i h) (hJ a i h) t : Emb1 (A.piece a) (X.piece i')) := by
            rintro _ rfl
            exact hLc a _ _
          exact key i (hJI a i h)
        exact ((show Continuous fun e : Emb1 (A.piece a) (X.piece i) =>
          (Sum.inr ⟨i, e⟩ : Slot (A.piece a) X) from continuous_inr.comp continuous_sigmaMk).comp
            hEc).congr fun t => (hxe t a i h).symm) _
    refine ⟨⟨x, hxc⟩, ContinuousMap.ext fun t => Subtype.ext (funext fun a => ?_)⟩
    change Slot.comp f.1 ((x t).1 a) = _
    rcases h : o a with _ | j
    · have hα0 : α a = none := dif_neg fun ⟨j, hj⟩ => Option.some_ne_none j (hj.symm.trans h)
      rw [Hom.eq_inl_of_index (x t) (by rw [hxi]; exact hα0), Slot.comp_inl,
        Hom.eq_inl_of_index (y t) ((ho a t).trans h)]
    · obtain ⟨i, hi⟩ : ∃ i, α a = some i := ⟨_, dif_pos ⟨j, h⟩⟩
      obtain ⟨hif, hy⟩ := hE t a i hi j h
      rw [hxe t a i hi, hy]
      exact Slot.comp_inr_inr f.1 i _ (Hom.emb_spec f hif)

end FrFam

end FactorizationHomology
