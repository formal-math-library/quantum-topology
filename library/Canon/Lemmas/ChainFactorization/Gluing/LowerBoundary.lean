/-
Boundary fields of lower parts and gluing of cylinders to them.
-/
import Canon.BlobComplex.LowerPart
import Canon.Lemmas.ChainFactorization.Gluing.IntervalGluing

/-!
# Boundary fields of lower parts

The rest of `∂M`, the end at `t` and the side are glued along the two copies of `∂Y` to the
boundary of `M ∪ (Y × [0, t])`, and a cylinder on `[r, s]` glues to `M ∪ (Y × [0, r])`.
-/

open Set Topology

noncomputable section

namespace BlobComplex

namespace CollaredGluing

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y} (X : CollaredGluing p p') {r s t : ℝ} (h0 : 0 < t) (h1 : t < 1)

/-- The rest, the end at `t` and the side, mapped to the boundary of the lower part. -/
def lowerParts : (p.rest.sum Y).sum (Y.side h0) → (X.lower h0 h1).boundary :=
  Sum.elim
    (Sum.elim
      (fun a => ⟨X.leftIncl h0 h1 (p.restIncl a).1,
        (X.mem_boundarySet_lower h0 h1 _).2 (Or.inl ⟨a, rfl⟩)⟩)
      fun y => ⟨X.collarIncl h0 h1 (y, ⟨t, h0.le, le_rfl⟩),
        (X.mem_boundarySet_lower h0 h1 _).2 (Or.inr ⟨_, Or.inr rfl, rfl⟩)⟩)
    fun q => ⟨X.collarIncl h0 h1 (q.1.1, q.2),
      (X.mem_boundarySet_lower h0 h1 _).2 (Or.inr ⟨(q.1.1, q.2), Or.inl q.1.2, rfl⟩)⟩

theorem continuous_lowerParts : Continuous (X.lowerParts h0 h1) :=
  continuous_sumElim.2 ⟨continuous_sumElim.2
    ⟨((X.leftIncl h0 h1).continuous.comp
        (continuous_subtype_val.comp p.restIncl.continuous)).subtype_mk _,
      ((X.collarIncl h0 h1).continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
    ((X.collarIncl h0 h1).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩

theorem lowerParts_surjective : Function.Surjective (X.lowerParts h0 h1) := by
  rintro ⟨x, hx⟩
  rcases (X.mem_boundarySet_lower h0 h1 x).1 hx with ⟨a, rfl⟩ | ⟨q, hq | hq, rfl⟩
  · exact ⟨Sum.inl (Sum.inl a), rfl⟩
  · exact ⟨Sum.inr (⟨q.1, hq⟩, q.2), rfl⟩
  · exact ⟨Sum.inl (Sum.inr q.1),
      Subtype.ext (congrArg (X.collarIncl h0 h1) (Prod.ext rfl (Subtype.ext hq.symm)))⟩

theorem lowerParts_rest_ne_end (a : p.rest) (y : Y) :
    X.lowerParts h0 h1 (Sum.inl (Sum.inl a)) ≠ X.lowerParts h0 h1 (Sum.inl (Sum.inr y)) :=
  fun he => h0.ne' ((X.leftIncl_eq_collarIncl_iff h0 h1 _ _).1 (congrArg Subtype.val he)).2

theorem lowerParts_inl_injective :
    Function.Injective fun q : p.rest.sum Y => X.lowerParts h0 h1 (Sum.inl q) := by
  rintro (a | y) (b | z) he
  · exact congrArg Sum.inl (p.restIncl_injective (Subtype.ext (X.left_injective
      (congrArg Subtype.val (congrArg Subtype.val he)))))
  · exact (X.lowerParts_rest_ne_end h0 h1 a z he).elim
  · exact (X.lowerParts_rest_ne_end h0 h1 b y he.symm).elim
  · exact congrArg Sum.inr (congrArg Prod.fst
      (X.collarIncl_injective h0 h1 (congrArg Subtype.val he)))

end CollaredGluing

namespace CollaredGluing

variable {k : ℕ}

/-- The gluing of the rest, the end and the side along the two copies of `∂Y`. -/
def lowerCorners {M M' : Manifold (k + 2)} {Y : Manifold (k + 1)} {p : BoundaryPart M Y}
    {p' : BoundaryPart M' Y} (X : CollaredGluing p p') {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Gluing ((p.rest.sum Y).sum (Y.side h0)) (X.lower h0 h1).boundary where
  seam := Y.boundary.sum Y.boundary
  fst := ⟨fun q => ⟨Sum.inl
      (Manifold.boundarySum p.rest Y (Sum.map p.seamHomeo id q : p.rest.boundary.sum Y.boundary)).1,
      (Manifold.inl_mem_boundarySet _).2 (Manifold.boundarySum p.rest Y _).2⟩,
    Continuous.subtype_mk (continuous_inl.comp (continuous_subtype_val.comp
      ((Manifold.boundarySum p.rest Y).continuous.comp
        (p.seamHomeo.continuous.sumMap continuous_id)))) _⟩
  snd := ⟨fun q => ⟨Sum.inr (Y.boundary.endsHomeo h0 (Manifold.rim_boundary Y) q).1,
      (Manifold.inr_mem_boundarySet (X := p.rest.sum Y) (Y := Y.side h0) _).2
        (Y.boundary.endsHomeo h0 (Manifold.rim_boundary Y) q).2⟩,
    Continuous.subtype_mk (continuous_inr.comp (continuous_subtype_val.comp
      (Y.boundary.endsHomeo h0 (Manifold.rim_boundary Y)).continuous)) _⟩
  fst_injective _ _ he := (p.seamHomeo.injective.sumMap Function.injective_id)
    ((Manifold.boundarySum p.rest Y).injective
      (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))))
  snd_injective _ _ he := (Y.boundary.endsHomeo h0 (Manifold.rim_boundary Y)).injective
    (Subtype.ext (Sum.inr.inj (congrArg Subtype.val he)))
  disjoint_range := disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := ⟨X.lowerParts h0 h1, X.continuous_lowerParts h0 h1⟩
  proj_surjective := X.lowerParts_surjective h0 h1
  proj_eq_iff x y := by
    have hseam : ∀ z : Y.boundary, p.restIncl (p.seamHomeo z).1 = p.incl z.1 := fun z =>
      congrArg Subtype.val (p.isEmbedding_restIncl_rim.toHomeomorph.apply_symm_apply _)
    have hmix : ∀ (a : p.rest.sum Y) (q : Y.side h0),
        X.lowerParts h0 h1 (Sum.inl a) = X.lowerParts h0 h1 (Sum.inr q) →
        (∃ z : Y.boundary, a = Sum.inl (p.seamHomeo z).1 ∧ q = (z, ⟨0, le_rfl, h0.le⟩)) ∨
          ∃ z : Y.boundary, a = Sum.inr z.1 ∧ q = (z, ⟨t, h0.le, le_rfl⟩) := by
      rintro (a | y) ⟨⟨z, hz⟩, u⟩ he
      · obtain ⟨h₁, h₂⟩ := (X.leftIncl_eq_collarIncl_iff h0 h1 _ _).1 (congrArg Subtype.val he)
        refine Or.inl ⟨⟨z, hz⟩, congrArg Sum.inl (p.restIncl_injective ?_),
          Prod.ext rfl (Subtype.ext h₂)⟩
        exact (Subtype.ext h₁.symm).trans (hseam ⟨z, hz⟩).symm
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1
          (X.collarIncl_injective h0 h1 (congrArg Subtype.val he))
        exact Or.inr ⟨⟨z, hz⟩, congrArg Sum.inr h₁, Prod.ext rfl h₂.symm⟩
    have hfst : ∀ z : Y.boundary, (X.lowerParts h0 h1 (Sum.inl (Sum.inl (p.seamHomeo z).1))) =
        X.lowerParts h0 h1 (Sum.inr (z, ⟨0, le_rfl, h0.le⟩)) := fun z => by
      refine Subtype.ext ((X.leftIncl_eq_collarIncl_iff h0 h1 _ _).2 ⟨?_, rfl⟩)
      rw [hseam]
    constructor
    · intro he
      rcases x with x | x <;> rcases y with y | y
      · exact Or.inl (congrArg Sum.inl (X.lowerParts_inl_injective h0 h1 he))
      · rcases hmix x y he with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
        exacts [Or.inr ⟨Sum.inl z, Or.inl ⟨rfl, rfl⟩⟩, Or.inr ⟨Sum.inr z, Or.inl ⟨rfl, rfl⟩⟩]
      · rcases hmix y x he.symm with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
        exacts [Or.inr ⟨Sum.inl z, Or.inr ⟨rfl, rfl⟩⟩, Or.inr ⟨Sum.inr z, Or.inr ⟨rfl, rfl⟩⟩]
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1
          (X.collarIncl_injective h0 h1 (congrArg Subtype.val he))
        exact Or.inl (congrArg Sum.inr (Prod.ext (Subtype.ext h₁) h₂))
    · rintro (rfl | ⟨q | q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      exacts [rfl, hfst q, (hfst q).symm, rfl, rfl]

end CollaredGluing

namespace CollaredGluing

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y} (X : CollaredGluing p p') {r s : ℝ}

/-- The gluing of a cylinder to the lower part. -/
def lowerGlue (hr : 0 < r) (h : r < s) (hs : s < 1) :
    Gluing ((X.lower hr (h.trans hs)).sum (Y.cylinder h)) (X.lower (hr.trans h) hs) where
  seam := Y
  fst := ⟨fun y => ⟨Sum.inl (X.lowerParts hr (h.trans hs) (Sum.inl (Sum.inr y))).1,
      (Manifold.inl_mem_boundarySet (X := X.lower hr (h.trans hs)) (Y := Y.cylinder h) _).2
        (X.lowerParts hr (h.trans hs) (Sum.inl (Sum.inr y))).2⟩,
    Continuous.subtype_mk (continuous_inl.comp (continuous_subtype_val.comp
      ((X.continuous_lowerParts hr (h.trans hs)).comp (continuous_inl.comp continuous_inr)))) _⟩
  snd := ⟨fun y => ⟨Sum.inr (Y.endIncl h ⟨r, left_mem_Icc.2 h.le⟩ (Or.inl rfl) y).1,
      (Manifold.inr_mem_boundarySet (X := X.lower hr (h.trans hs)) (Y := Y.cylinder h) _).2
        (Y.endIncl h _ (Or.inl rfl) y).2⟩,
    Continuous.subtype_mk
      (continuous_inr.comp (continuous_subtype_val.comp (ContinuousMap.continuous _))) _⟩
  fst_injective a b he := Sum.inr.inj (X.lowerParts_inl_injective hr (h.trans hs)
    (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))))
  snd_injective a b he := show a = b from
    congrArg Prod.fst (Sum.inr.inj (congrArg Subtype.val he) : ((a, _) : Y × Icc r s) = (b, _))
  disjoint_range := disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := ⟨Sum.elim
      (fun x => ⟨x.1, union_subset_union le_rfl (image_mono fun q hq => le_trans hq h.le) x.2⟩)
      (fun q => ⟨X.collar (q.1, ⟨q.2.1, hr.le.trans q.2.2.1, q.2.2.2.trans hs.le⟩),
        Or.inr ⟨_, q.2.2.2, rfl⟩⟩),
    continuous_sumElim.2 ⟨continuous_subtype_val.subtype_mk _,
      (X.collar.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_snd) _))).subtype_mk _⟩⟩
  proj_surjective := by
    rintro ⟨x, hx | ⟨q, hq, rfl⟩⟩
    · exact ⟨Sum.inl ⟨x, Or.inl hx⟩, rfl⟩
    · rcases le_total (q.2 : ℝ) r with hq' | hq'
      · exact ⟨Sum.inl ⟨X.collar q, Or.inr ⟨q, hq', rfl⟩⟩, rfl⟩
      · exact ⟨Sum.inr (q.1, ⟨q.2.1, hq', hq⟩), rfl⟩
  proj_eq_iff x y := by
    have hmix : ∀ (x : X.lower hr (h.trans hs)) (q : Y.cylinder h),
        x.1 = X.collar (q.1, ⟨q.2.1, hr.le.trans q.2.2.1, q.2.2.2.trans hs.le⟩) →
        x = (X.lowerParts hr (h.trans hs) (Sum.inl (Sum.inr q.1))).1 ∧
          q = (Y.endIncl h ⟨r, left_mem_Icc.2 h.le⟩ (Or.inl rfl) q.1).1 := by
      intro x q he
      rcases x.2 with ⟨m, hm⟩ | ⟨q', hq', hqx⟩
      · have : (q.2 : ℝ) = 0 := ((X.left_eq_collar_iff m _).1 (hm.trans he)).2
        have := q.2.2.1
        linarith
      · have hqq := X.collar_injective (hqx.trans he)
        have hr' : (q.2 : ℝ) = r := by
          refine le_antisymm ?_ q.2.2.1
          rw [hqq] at hq'
          exact hq'
        refine ⟨Subtype.ext (he.trans (congrArg X.collar (Prod.ext rfl (Subtype.ext hr')))),
          Prod.ext rfl (Subtype.ext hr')⟩
    constructor
    · intro he
      have he := congrArg Subtype.val he
      rcases x with x | x <;> rcases y with y | y
      · exact Or.inl (congrArg Sum.inl (Subtype.ext he))
      · obtain ⟨h₁, h₂⟩ := hmix x y he
        exact Or.inr ⟨y.1, Or.inl ⟨congrArg Sum.inl h₁, congrArg Sum.inr h₂⟩⟩
      · obtain ⟨h₁, h₂⟩ := hmix y x he.symm
        exact Or.inr ⟨x.1, Or.inr ⟨congrArg Sum.inr h₂, congrArg Sum.inl h₁⟩⟩
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (X.collar_injective he)
        exact Or.inl (congrArg Sum.inr (Prod.ext h₁ (Subtype.ext (Subtype.ext_iff.1 h₂ :))))
    · rintro (rfl | ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> rfl

end CollaredGluing

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields n)

/-- The rest, the end and the side give a field on the boundary of the lower part. -/
theorem exists_lowerBoundary : ∀ {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k}
    {p : BoundaryPart M Y} {p' : BoundaryPart M' Y} (X : CollaredGluing p p') (hk : k ≤ n)
    (d : S.BoundaryValue Y) (c : S.Field p.rest) (a : S.Field Y),
    p.Restricts d c → S.HasBoundary a d → ∀ {t : ℝ} (h0 : 0 < t) (h1 : t < 1),
      ∃ e, S.Assembles (X.lowerParts h0 h1)
        (S.sumEquiv _ _ (S.sumEquiv p.rest Y (c, a), S.sideField Y hk d h0)) e
  | 0, _, _, Y, p, _, X, _, _, _, _, _, _, t, h0, h1 => by
    have : IsEmpty (Y.side h0) := inferInstanceAs (IsEmpty (↥Y.rim × _))
    refine ⟨_, Assembles.homeo (Manifold.homeoOfBijective _ (X.continuous_lowerParts h0 h1)
      ⟨?_, X.lowerParts_surjective h0 h1⟩) _⟩
    rintro (x | x) (y | y) he
    exacts [congrArg Sum.inl (X.lowerParts_inl_injective h0 h1 he), isEmptyElim y, isEmptyElim x,
      isEmptyElim x]
  | m + 1, _, _, Y, p, _, X, hk, d, c, a, hc, ha, t, h0, h1 => by
    let B := Y.boundary
    let e₀ := B.endsHomeo h0 (Manifold.rim_boundary Y)
    let j₁ : B.sum B ≃ₜ (p.rest.sum Y).boundary :=
      ((p.seamHomeo : B ≃ₜ p.rest.boundary).sumCongr (Homeomorph.refl B) :
          B.sum B ≃ₜ p.rest.boundary.sum Y.boundary).trans (Manifold.boundarySum p.rest Y)
    let j : (B.sum B).sum (B.sum B) ≃ₜ ((p.rest.sum Y).sum (Y.side h0)).boundary :=
      (j₁.sumCongr e₀ :
        (B.sum B).sum (B.sum B) ≃ₜ (p.rest.sum Y).boundary.sum (Y.side h0).boundary).trans
          (Manifold.boundarySum (p.rest.sum Y) (Y.side h0))
    have hside : S.bd (S.sideField Y hk d h0) = S.map e₀ (S.sumEquiv B B (d, d)) :=
      S.bd_map_prod B hk (Manifold.rim_boundary Y) d h0
    have hval : S.map j (S.sumEquiv _ _ (S.sumEquiv B B (d, d), S.sumEquiv B B (d, d))) =
        S.bd (S.sumEquiv _ _ (S.sumEquiv p.rest Y (c, a), S.sideField Y hk d h0)) := by
      rw [S.bd_sumEquiv, S.bd_sumEquiv, hside, show S.bd a = d from ha, ← hc]
      refine (S.map_trans _ _ _).trans (congrArg _ ?_)
      refine (S.map_sumEquiv (Y' := (Y.side h0).boundary) j₁ e₀ _ _).trans
        (congrArg (S.sumEquiv _ _) (Prod.ext ?_ rfl))
      refine (S.map_trans _ _ _).trans (congrArg _ ?_)
      exact (S.map_sumEquiv (X' := p.rest.boundary) p.seamHomeo (Homeomorph.refl B) d d).trans
        (congrArg (S.sumEquiv p.rest.boundary Y.boundary)
          (Prod.ext (y := (S.map p.seamHomeo d, d)) rfl (S.map_refl B d)))
    obtain ⟨w, -, hw⟩ := S.exists_glue_of_seams (X.lowerCorners h0 h1) (Nat.le_of_succ_le hk) j
      (fun q => Subtype.ext (by rcases q with (q | q) | (q | q) <;> rfl)) _ hval.symm
    exact ⟨w, hw⟩

end SystemOfFields

end BlobComplex

end
