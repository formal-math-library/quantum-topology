/-
The system of fields of maps to a space.
-/
import Canon.BlobComplex.Fields
import Canon.Lemmas.BlobComplex.Interior

/-!
# Maps to a space as a system of fields

Gluing is the factorisation through the glued manifold, a product field the composite with the
projection.
-/

noncomputable section

namespace BlobComplex.MapModel

open Classical

variable (n : ℕ) (T : Type) [TopologicalSpace T]

/-- The fields of maps to `T`, in dimensions at most `n`. -/
abbrev MapField {k : ℕ} (X : Manifold k) : Type := {_f : C(X, T) // k ≤ n}

variable {n T}

theorem MapField.ext {k : ℕ} {X : Manifold k} {f g : MapField n T X}
    (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- Transport along a homeomorphism. -/
def mapEquiv {k : ℕ} {X Y : Manifold k} (e : X ≃ₜ Y) : MapField n T X ≃ MapField n T Y where
  toFun f := ⟨f.1.comp ⟨e.symm, e.symm.continuous⟩, f.2⟩
  invFun f := ⟨f.1.comp ⟨e, e.continuous⟩, f.2⟩
  left_inv f := MapField.ext fun x => by simp
  right_inv f := MapField.ext fun x => by simp

/-- Fields on a disjoint union. -/
def sumMaps {k : ℕ} (X Y : Manifold k) :
    MapField n T X × MapField n T Y ≃ MapField n T (X.sum Y) where
  toFun f := ⟨⟨Sum.elim f.1.1 f.2.1, continuous_sumElim.2 ⟨f.1.1.continuous, f.2.1.continuous⟩⟩,
    f.1.2⟩
  invFun f := (⟨f.1.comp ⟨Sum.inl, continuous_inl⟩, f.2⟩, ⟨f.1.comp ⟨Sum.inr, continuous_inr⟩, f.2⟩)
  left_inv f := rfl
  right_inv f := MapField.ext fun x => by rcases x with x | x <;> rfl

/-- The factorisation through a gluing, if there is one. -/
def glueMaps {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) (f : MapField n T X) :
    Option (MapField n T W) :=
  if h : ∃ w : C(W, T), ∀ x, w (g.proj x) = f.1 x then some ⟨h.choose, f.2⟩ else none

theorem glueMaps_eq_some {k : ℕ} {X W : Manifold (k + 1)} {g : Gluing X W} {f : MapField n T X}
    {w : MapField n T W} : glueMaps g f = some w ↔ ∀ x, w.1 (g.proj x) = f.1 x := by
  constructor
  · intro h
    unfold glueMaps at h
    split_ifs at h with he
    obtain rfl := Option.some.inj h
    exact he.choose_spec
  · intro h
    rw [glueMaps, dif_pos ⟨w.1, h⟩]
    refine congrArg some (MapField.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := g.proj_surjective y
    rw [(Exists.choose_spec (⟨w.1, h⟩ : ∃ w : C(W, T), ∀ x, w (g.proj x) = f.1 x) x), h]

/-- A field glues exactly if it agrees on the two copies of the seam. -/
theorem exists_glueMaps_iff {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W)
    (f : MapField n T X) :
    (∃ w, glueMaps g f = some w) ↔ ∀ p, f.1 (g.fst p).1 = f.1 (g.snd p).1 := by
  constructor
  · rintro ⟨w, hw⟩ p
    rw [glueMaps_eq_some] at hw
    rw [← hw, ← hw, (g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩)]
  · intro h
    have hq : Topology.IsQuotientMap g.proj :=
      g.proj.continuous.isClosedMap.isQuotientMap g.proj.continuous g.proj_surjective
    have hf : ∀ x y, g.proj x = g.proj y → f.1 x = f.1 y := fun x y e => by
      rcases (g.proj_eq_iff x y).1 e with rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [rfl, h p, (h p).symm]
    exact ⟨⟨hq.lift f.1 fun x y e => hf x y e, f.2⟩,
      glueMaps_eq_some.2 fun x => ContinuousMap.congr_fun
          (hq.lift_comp f.1 fun x y e => hf x y e) x⟩

theorem glueAlong_eq_some : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W)
    (f : MapField n T X) (w : MapField n T W),
    FieldOps.glueAlong mapEquiv glueMaps h f = some w ↔ ∀ x, w.1 (h.proj x) = f.1 x
  | _, _, _, .homeo e, f, w => by
    constructor
    · intro h x
      obtain rfl := Option.some.inj h
      exact congrArg f.1 (e.symm_apply_apply x)
    · intro h
      refine congrArg some (MapField.ext fun y => ?_)
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (congrArg f.1 (e.symm_apply_apply x)).trans (h x).symm
  | _, _, _, .glue g h, f, w => by
    show (glueMaps g f).bind _ = some w ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨z, hz, hw⟩ x
      exact ((glueAlong_eq_some h z w).1 hw (g.proj x)).trans (glueMaps_eq_some.1 hz x)
    · intro hw
      exact ⟨⟨w.1.comp h.proj, f.2⟩, glueMaps_eq_some.2 hw,
        (glueAlong_eq_some h _ w).2 fun _ => rfl⟩

theorem restrictsTo {k : ℕ} {X Z : Manifold k} {d : MapField n T X} {i : C(Z, X)}
    {a : MapField n T Z} (ha : ∀ z, d.1 (i z) = a.1 z) :
    FieldOps.RestrictsTo mapEquiv glueMaps sumMaps d i a := fun R h hi _ =>
  ⟨⟨d.1.comp (h.proj.comp ⟨Sum.inr, continuous_inr⟩), d.2⟩,
    (glueAlong_eq_some h _ d).2 fun x => by
      rcases x with z | r
      · exact (congrArg d.1 (hi z)).trans (ha z)
      · rfl⟩

variable (n T)

/-- Maps to `T` form a system of fields. -/
def maps : SystemOfFields n where
  Field := MapField n T
  isEmpty_field _ hk := ⟨fun f => absurd f.2 (not_le.2 hk)⟩
  nonempty_unique_field X hk hX :=
    ⟨{ default := ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, hk⟩
       uniq := fun f => MapField.ext fun x => isEmptyElim x }⟩
  map := mapEquiv
  map_refl _ _ := rfl
  map_trans _ _ _ := rfl
  bd {k X} f := ⟨f.1.comp X.boundaryIncl, (Nat.le_succ k).trans f.2⟩
  bd_map _ _ := rfl
  sumEquiv := sumMaps
  map_sumEquiv e e' x y := MapField.ext fun p => by rcases p with p | p <;> rfl
  map_sumComm X Y x y := MapField.ext fun p => by rcases p with p | p <;> rfl
  map_sumAssoc X Y Z x y z := MapField.ext fun p => by rcases p with p | p | p <;> rfl
  bd_sumEquiv X Y x y := MapField.ext fun p => by
    obtain ⟨q, rfl⟩ := (Manifold.boundarySum X Y).surjective p
    refine Eq.trans ?_ (congrArg (sumMaps X.boundary Y.boundary
      (⟨x.1.comp X.boundaryIncl, (Nat.le_succ _).trans x.2⟩,
        ⟨y.1.comp Y.boundaryIncl, (Nat.le_succ _).trans y.2⟩)).1
      ((Manifold.boundarySum X Y).symm_apply_apply q)).symm
    rcases q with q | q <;> rfl
  glue := glueMaps
  isSome_glue g R h hh x a r har := by
    refine Option.isSome_iff_exists.2 ((exists_glueMaps_iff g x).2 fun p => ?_)
    have h₁ := (glueAlong_eq_some h _ _).1 har (Sum.inl (Sum.inl p))
    have h₂ := (glueAlong_eq_some h _ _).1 har (Sum.inl (Sum.inr p))
    exact ((congrArg x.1 (congrArg Subtype.val (hh (Sum.inl p)))).symm.trans h₁).trans
      ((congrArg x.1 (congrArg Subtype.val (hh (Sum.inr p)))).symm.trans h₂).symm
  exists_split_of_isSome_glue g R h hh _ x hx := by
    rw [Option.isSome_iff_exists, exists_glueMaps_iff] at hx
    refine ⟨⟨x.1.comp ((Manifold.boundaryIncl _).comp g.fst), ?_⟩,
      ⟨x.1.comp ((Manifold.boundaryIncl _).comp (h.proj.comp ⟨Sum.inr, continuous_inr⟩)), ?_⟩,
      (glueAlong_eq_some h _ _).2 fun p => ?_⟩
    · exact (Nat.le_succ _).trans x.2
    · exact (Nat.le_succ _).trans x.2
    rcases p with (p | p) | p
    · exact congrArg x.1 (congrArg Subtype.val (hh _))
    · exact (congrArg x.1 (congrArg Subtype.val (hh _))).trans (hx p).symm
    · rfl
  glue_injective g x y hx hxy := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hx
    exact MapField.ext fun p =>
      (glueMaps_eq_some.1 hw p).symm.trans (glueMaps_eq_some.1 (hxy ▸ hw) p)
  glue_map g g' e e' he x := by
    refine Option.ext fun w => ?_
    simp only [Option.map_eq_some_iff]
    constructor
    · intro hw
      refine ⟨(mapEquiv e').symm w, glueMaps_eq_some.2 fun p => ?_, Equiv.apply_symm_apply _ _⟩
      exact (congrArg w.1 (he p).symm).trans
        ((glueMaps_eq_some.1 hw (e p)).trans (congrArg x.1 (e.symm_apply_apply p)))
    · rintro ⟨z, hz, rfl⟩
      refine glueMaps_eq_some.2 fun p => ?_
      obtain ⟨p, rfl⟩ := e.surjective p
      exact ((congrArg (mapEquiv e' z).1 (he p)).trans (congrArg z.1 (e'.symm_apply_apply _))).trans
        ((glueMaps_eq_some.1 hz p).trans (congrArg x.1 (e.symm_apply_apply p)).symm)
  glue_sumEquiv {k X W Z V} g₁ g₂ g' hl hr x z := by
    refine Option.ext fun w => ?_
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · intro hw
      have hw' := glueMaps_eq_some.1 hw
      refine ⟨⟨w.1.comp ⟨Sum.inl, continuous_inl⟩, w.2⟩, glueMaps_eq_some.2 fun p =>
          (congrArg w.1 (hl p).symm).trans (hw' (Sum.inl p)),
        ⟨w.1.comp ⟨Sum.inr, continuous_inr⟩, w.2⟩, glueMaps_eq_some.2 fun p =>
          (congrArg w.1 (hr p).symm).trans (hw' (Sum.inr p)), MapField.ext fun p => ?_⟩
      rcases p with p | p <;> rfl
    · rintro ⟨v, hv, u, hu, rfl⟩
      refine glueMaps_eq_some.2 fun p => ?_
      rcases p with p | p
      · exact (congrArg (sumMaps W V (v, u)).1 (hl p)).trans (glueMaps_eq_some.1 hv p)
      · exact (congrArg (sumMaps W V (v, u)).1 (hr p)).trans (glueMaps_eq_some.1 hu p)
  bd_glue g R h h' hh hh' x w a r har hw := (glueAlong_eq_some h' _ _).2 fun p =>
    ((congrArg w.1 (hh' p)).trans (glueMaps_eq_some.1 hw _)).trans
      ((glueAlong_eq_some h _ _).1 har (Sum.inr p))
  bd_glue_congr {k X W} g x y w hxy hw := by
    have hxy' : ∀ b : X.boundary, x.1 b.1 = y.1 b.1 := fun b =>
      congrArg (fun f : MapField n T X.boundary => f.1 b) hxy
    obtain ⟨w', hw'⟩ := (exists_glueMaps_iff g y).2 fun p => by
      rw [← hxy', ← hxy']
      exact (exists_glueMaps_iff g x).1 ⟨w, hw⟩ p
    refine ⟨w', hw', MapField.ext fun b => ?_⟩
    obtain ⟨q, hq⟩ := g.proj_surjective b.1
    have hqb : q ∈ TopManifold.boundary (k + 1) X := by
      by_contra hn
      exact g.proj_notMem_boundary hn (hq ▸ b.2)
    show w.1 b.1 = w'.1 b.1
    rw [← hq, glueMaps_eq_some.1 hw, glueMaps_eq_some.1 hw']
    exact hxy' ⟨q, hqb⟩
  glue_assoc h h' hp x w w' hw hw' := MapField.ext fun y => by
    obtain ⟨p, rfl⟩ := h.proj_surjective y
    exact ((glueAlong_eq_some h x w).1 hw p).trans
      ((congrArg w'.1 (DFunLike.congr_fun hp p)).trans ((glueAlong_eq_some h' x w').1 hw' p)).symm
  prod Y hk f := ⟨f.1.comp ⟨Prod.fst, continuous_fst⟩, hk⟩
  map_prod hk e f hf c := MapField.ext fun p => by
    obtain ⟨q, rfl⟩ := f.surjective p
    show c.1 (f.symm (f q)).1 = c.1 (e.symm (f q).1)
    rw [f.symm_apply_apply, hf, e.symm_apply_apply]
  prod_sumEquiv X Y hk x y := MapField.ext fun p => by rcases p with p | p <;> rfl
  bd_prod_end Y hk c i t _ hi := restrictsTo fun y => congrArg c.1 (congrArg Prod.fst (hi y))
  bd_prod_side Y hk hk' c i hi := restrictsTo fun p => congrArg c.1 (congrArg Prod.fst (hi p))
  glue_prod hk g g' hg x w hw := glueMaps_eq_some.2 fun p =>
    (congrArg w.1 (congrArg Prod.fst (hg p))).trans (glueMaps_eq_some.1 hw p.1)
  glue_prod_interval Y hk g hg c := glueMaps_eq_some.2 fun p => by
    rcases p with ⟨y, t⟩ | ⟨y, t⟩
    · exact congrArg c.1 (hg y t).1
    · exact congrArg c.1 (hg y t).2.2.1
  exists_extendedIsotopic_glue {k X W} g R h h' _ _ w r _ :=
    ⟨w, ⟨w.1.comp g.proj, w.2⟩, Relation.EqvGen.refl _, glueMaps_eq_some.2 fun _ => rfl⟩
  exists_dense_splittable g R h h' _ _ _ w := fun f => subset_closure fun i =>
      ⟨⟨(w i).1.comp (f.1.comp g.proj), (w i).2⟩, (glueAlong_eq_some _ _ _).2 fun _ => rfl⟩
  exists_dense_splittable_rel g R h h' _ _ _ w r _ := fun f => subset_closure fun i =>
      ⟨⟨(w i).1.comp (f.1.comp g.proj), (w i).2⟩, (glueAlong_eq_some _ _ _).2 fun _ => rfl⟩

end BlobComplex.MapModel

end
