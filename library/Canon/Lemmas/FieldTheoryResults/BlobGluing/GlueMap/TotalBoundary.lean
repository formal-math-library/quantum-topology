/-
The boundary value of a whole collared gluing, and cutting it at a level.
-/
import Canon.BlobComplex.BoundaryFields
import Canon.BlobComplex.Action
import Canon.BlobComplex.DisjointUnion
import Canon.Lemmas.ChainFactorization.Gluing.CutOpen
import Canon.Lemmas.ChainFactorization.Gluing.Rests

/-!
# Cutting a collared gluing at a level

The boundary of `M ∪ (Y × [0, 1]) ∪ M'` is glued from the two rests and the side along two copies
of `∂Y`, so boundary values of the rests that restrict to `d` give one of the whole with the
product field of `d` on the side.  At every level of the collar the collared gluing is glued from
the part below and the part above, and this boundary value is cut open to theirs.

## Main definitions

* `FieldTheoryResults.BlobGluing.totalGlue`: the gluing of the parts below and above a level.
* `FieldTheoryResults.BlobGluing.totalField`: the boundary value of the whole collared gluing.

## Main results

* `FieldTheoryResults.BlobGluing.gluesTo_total`: the boundary values below and above a level glue to it.
-/

open Set Topology BlobComplex

noncomputable section

namespace FieldTheoryResults.BlobGluing

section Geometry

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y} (X : CollaredGluing p p')

/-- The two rests and the side, mapped to the boundary of the collared gluing. -/
def totalParts : (p.rest.sum p'.rest).sum (Y.side (zero_lt_one' ℝ)) → X.total.boundary :=
  Sum.elim
    (Sum.elim
      (fun a => ⟨X.left (p.restIncl a).1, X.boundarySet_eq.ge (Or.inl (Or.inl ⟨a, rfl⟩))⟩)
      fun a => ⟨X.right (p'.restIncl a).1, X.boundarySet_eq.ge (Or.inl (Or.inr ⟨a, rfl⟩))⟩)
    fun q => ⟨X.collar (q.1.1, q.2),
      X.boundarySet_eq.ge (Or.inr ⟨(q.1.1, q.2), q.1.2, rfl⟩)⟩

/-- The parts of the boundary are mapped continuously. -/
theorem continuous_totalParts : Continuous (totalParts X) :=
  continuous_sumElim.2 ⟨continuous_sumElim.2
    ⟨(X.left.continuous.comp
        (continuous_subtype_val.comp p.restIncl.continuous)).subtype_mk _,
      (X.right.continuous.comp
        (continuous_subtype_val.comp p'.restIncl.continuous)).subtype_mk _⟩,
    (X.collar.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩

/-- The two rests and the side cover the boundary. -/
theorem totalParts_surjective : Function.Surjective (totalParts X) := by
  rintro ⟨x, hx⟩
  rcases X.boundarySet_eq.le hx with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨q, hq, rfl⟩
  · exact ⟨Sum.inl (Sum.inl a), rfl⟩
  · exact ⟨Sum.inl (Sum.inr a), rfl⟩
  · exact ⟨Sum.inr (⟨q.1, hq⟩, q.2), rfl⟩

/-- The two rests do not meet in the collared gluing. -/
theorem totalParts_inl_injective :
    Function.Injective fun q : p.rest.sum p'.rest => totalParts X (Sum.inl q) := by
  rintro (a | a) (b | b) he <;> have he := congrArg Subtype.val he
  · exact congrArg Sum.inl (p.restIncl_injective (Subtype.ext (X.left_injective he)))
  · exact (X.left_ne_right _ _ he).elim
  · exact (X.left_ne_right _ _ he.symm).elim
  · exact congrArg Sum.inr (p'.restIncl_injective (Subtype.ext (X.right_injective he)))

variable {t : ℝ} (h0 : 0 < t) (h1 : t < 1)

/-- A point of the parts below and above a level lies on the level. -/
theorem eq_level_of_val_eq (x : X.lower h0 h1)
    (z : X.symm.lower (sub_pos.2 h1) (sub_lt_self 1 h0)) (he : x.1 = z.1) :
    ∃ y, x = (X.lowerParts h0 h1 (Sum.inl (Sum.inr y))).1 ∧
      z = (X.symm.lowerParts (sub_pos.2 h1) (sub_lt_self 1 h0) (Sum.inl (Sum.inr y))).1 := by
  rcases x.2 with ⟨m, hm⟩ | ⟨q, hq, hqx⟩
  · rcases z.2 with ⟨m', hm'⟩ | ⟨q', hq', hqz⟩
    · exact (X.left_ne_right m m' (hm.trans (he.trans hm'.symm))).elim
    · have h₂ : (1 : ℝ) - q'.2 = 0 :=
        ((X.left_eq_collar_iff m (Y.reflection q')).1 (hm.trans (he.trans hqz.symm))).2
      exact absurd (show (q'.2 : ℝ) ≤ 1 - t from hq') (by linarith)
  · rcases z.2 with ⟨m', hm'⟩ | ⟨q', hq', hqz⟩
    · have h₂ : (q.2 : ℝ) = 1 :=
        ((X.right_eq_collar_iff m' q).1 (hm'.trans (he.symm.trans hqx.symm))).2
      exact absurd (show (q.2 : ℝ) ≤ t from hq) (by linarith)
    · have hqq : q = Y.reflection q' := X.collar_injective (hqx.trans (he.trans hqz.symm))
      have h₂ : (q.2 : ℝ) = 1 - q'.2 := congrArg (fun a : Y.cylinder _ => (a.2 : ℝ)) hqq
      have hq₁ : (q.2 : ℝ) ≤ t := hq
      have hq₂ : (q'.2 : ℝ) ≤ 1 - t := hq'
      refine ⟨q.1, Subtype.ext (hqx.symm.trans (congrArg X.collar
          (Prod.ext rfl (Subtype.ext (show (q.2 : ℝ) = t by linarith))))),
        Subtype.ext (hqz.symm.trans (congrArg X.symm.collar
          (Prod.ext (congrArg Prod.fst hqq).symm
            (Subtype.ext (show (q'.2 : ℝ) = 1 - t by linarith)))))⟩

/-- **Gluing at a level**: the collared gluing is glued from its part below the level `t` and
its part above along `Y × {t}`. -/
def totalGlue :
    Gluing ((X.lower h0 h1).sum (X.symm.lower (sub_pos.2 h1) (sub_lt_self 1 h0))) X.total where
  seam := Y
  fst := ⟨fun y => ⟨Sum.inl (X.lowerParts h0 h1 (Sum.inl (Sum.inr y))).1,
      (Manifold.inl_mem_boundarySet (X := X.lower h0 h1) _).2
        (X.lowerParts h0 h1 (Sum.inl (Sum.inr y))).2⟩,
    Continuous.subtype_mk (continuous_inl.comp (continuous_subtype_val.comp
      ((X.continuous_lowerParts h0 h1).comp (continuous_inl.comp continuous_inr)))) _⟩
  snd := ⟨fun y => ⟨Sum.inr
        (X.symm.lowerParts (sub_pos.2 h1) (sub_lt_self 1 h0) (Sum.inl (Sum.inr y))).1,
      (Manifold.inr_mem_boundarySet (Y := X.symm.lower (sub_pos.2 h1) (sub_lt_self 1 h0)) _).2
        (X.symm.lowerParts (sub_pos.2 h1) (sub_lt_self 1 h0) (Sum.inl (Sum.inr y))).2⟩,
    Continuous.subtype_mk (continuous_inr.comp (continuous_subtype_val.comp
      ((X.symm.continuous_lowerParts _ _).comp (continuous_inl.comp continuous_inr)))) _⟩
  fst_injective _ _ he := Sum.inr.inj (X.lowerParts_inl_injective h0 h1
    (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))))
  snd_injective _ _ he := Sum.inr.inj (X.symm.lowerParts_inl_injective _ _
    (Subtype.ext (Sum.inr.inj (congrArg Subtype.val he))))
  disjoint_range := disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := ⟨Sum.elim (fun x => x.1) (fun z => z.1),
    continuous_sumElim.2 ⟨continuous_subtype_val, continuous_subtype_val⟩⟩
  proj_surjective x := by
    rcases X.mem_range_or x with hx | ⟨q, rfl⟩ | hx
    · exact ⟨Sum.inl ⟨x, Or.inl hx⟩, rfl⟩
    · rcases le_total (q.2 : ℝ) t with hq | hq
      · exact ⟨Sum.inl ⟨X.collar q, Or.inr ⟨q, hq, rfl⟩⟩, rfl⟩
      · exact ⟨Sum.inr ⟨X.collar q, Or.inr ⟨Y.reflection q,
          show (1 : ℝ) - q.2 ≤ 1 - t by linarith,
          congrArg X.collar (Prod.ext rfl (Subtype.ext (sub_sub_cancel 1 (q.2 : ℝ))))⟩⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, Or.inl hx⟩, rfl⟩
  proj_eq_iff x y := by
    constructor
    · intro he
      rcases x with x | x <;> rcases y with y | y
      · exact Or.inl (congrArg Sum.inl (Subtype.ext he))
      · obtain ⟨w, h₁, h₂⟩ := eq_level_of_val_eq X h0 h1 x y he
        exact Or.inr ⟨w, Or.inl ⟨congrArg Sum.inl h₁, congrArg Sum.inr h₂⟩⟩
      · obtain ⟨w, h₁, h₂⟩ := eq_level_of_val_eq X h0 h1 y x he.symm
        exact Or.inr ⟨w, Or.inr ⟨congrArg Sum.inr h₂, congrArg Sum.inl h₁⟩⟩
      · exact Or.inl (congrArg Sum.inr (Subtype.ext he))
    · have key : ∀ w : Y, (X.lowerParts h0 h1 (Sum.inl (Sum.inr w))).1.1 =
          (X.symm.lowerParts (sub_pos.2 h1) (sub_lt_self 1 h0) (Sum.inl (Sum.inr w))).1.1 :=
        fun w => congrArg X.collar (Prod.ext rfl (Subtype.ext (sub_sub_cancel 1 t).symm))
      rintro (rfl | ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      exacts [rfl, key w, (key w).symm]

/-- The sides below and above a level, mapped to the whole side. -/
def sideJoin (Y : Manifold k) :
    (Y.side h0).sum (Y.side (sub_pos.2 h1)) → Y.side (zero_lt_one' ℝ) :=
  Sum.elim (fun q => (q.1, ⟨q.2.1, q.2.2.1, q.2.2.2.trans h1.le⟩))
    fun q => (q.1, ⟨1 - q.2, sub_nonneg.2 (q.2.2.2.trans (sub_le_self 1 h0.le)),
      sub_le_self 1 q.2.2.1⟩)

end Geometry

/-- The gluing of the two rests and the side of a collared gluing along the two copies of `∂Y`. -/
def totalCorners {k : ℕ} {M M' : Manifold (k + 2)} {Y : Manifold (k + 1)} {p : BoundaryPart M Y}
    {p' : BoundaryPart M' Y} (X : CollaredGluing p p') :
    Gluing ((p.rest.sum p'.rest).sum (Y.side (zero_lt_one' ℝ))) X.total.boundary where
  seam := Y.boundary.sum Y.boundary
  fst := ⟨fun q => ⟨Sum.inl (Manifold.boundarySum p.rest p'.rest
        (Sum.map p.seamHomeo p'.seamHomeo q : p.rest.boundary.sum p'.rest.boundary)).1,
      (Manifold.inl_mem_boundarySet _).2 (Manifold.boundarySum p.rest p'.rest _).2⟩,
    Continuous.subtype_mk (continuous_inl.comp (continuous_subtype_val.comp
      ((Manifold.boundarySum p.rest p'.rest).continuous.comp
        (p.seamHomeo.continuous.sumMap p'.seamHomeo.continuous)))) _⟩
  snd := ⟨fun q => ⟨Sum.inr
        (Y.boundary.endsHomeo (zero_lt_one' ℝ) (Manifold.rim_boundary Y) q).1,
      (Manifold.inr_mem_boundarySet (X := p.rest.sum p'.rest) (Y := Y.side (zero_lt_one' ℝ)) _).2
        (Y.boundary.endsHomeo (zero_lt_one' ℝ) (Manifold.rim_boundary Y) q).2⟩,
    Continuous.subtype_mk (continuous_inr.comp (continuous_subtype_val.comp
      (Y.boundary.endsHomeo (zero_lt_one' ℝ) (Manifold.rim_boundary Y)).continuous)) _⟩
  fst_injective _ _ he := (p.seamHomeo.injective.sumMap p'.seamHomeo.injective)
    ((Manifold.boundarySum p.rest p'.rest).injective
      (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))))
  snd_injective _ _ he :=
    (Y.boundary.endsHomeo (zero_lt_one' ℝ) (Manifold.rim_boundary Y)).injective
      (Subtype.ext (Sum.inr.inj (congrArg Subtype.val he)))
  disjoint_range := disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := ⟨totalParts X, continuous_totalParts X⟩
  proj_surjective := totalParts_surjective X
  proj_eq_iff x y := by
    have hmix : ∀ (a : p.rest.sum p'.rest) (q : Y.side (zero_lt_one' ℝ)),
        totalParts X (Sum.inl a) = totalParts X (Sum.inr q) →
        (∃ z : Y.boundary, a = Sum.inl (p.seamHomeo z).1 ∧ q = (z, ⟨0, le_rfl, zero_le_one⟩)) ∨
          ∃ z : Y.boundary,
            a = Sum.inr (p'.seamHomeo z).1 ∧ q = (z, ⟨1, zero_le_one, le_rfl⟩) := by
      rintro (a | a) ⟨⟨z, hz⟩, u⟩ he
      · obtain ⟨h₁, h₂⟩ := (X.left_eq_collar_iff _ _).1 (congrArg Subtype.val he)
        refine Or.inl ⟨⟨z, hz⟩, congrArg Sum.inl (p.restIncl_injective ?_),
          Prod.ext rfl (Subtype.ext h₂)⟩
        exact (Subtype.ext h₁.symm).trans
          (BoundaryPart.restIncl_seamHomeo_apply p ⟨z, hz⟩).symm
      · obtain ⟨h₁, h₂⟩ := (X.right_eq_collar_iff _ _).1 (congrArg Subtype.val he)
        refine Or.inr ⟨⟨z, hz⟩, congrArg Sum.inr (p'.restIncl_injective ?_),
          Prod.ext rfl (Subtype.ext h₂)⟩
        exact (Subtype.ext h₁.symm).trans
          (BoundaryPart.restIncl_seamHomeo_apply p' ⟨z, hz⟩).symm
    have hzero : ∀ z : Y.boundary, totalParts X (Sum.inl (Sum.inl (p.seamHomeo z).1)) =
        totalParts X (Sum.inr (z, ⟨0, le_rfl, zero_le_one⟩)) := fun z =>
      Subtype.ext ((X.left_eq_collar_iff _ _).2
        ⟨congrArg Subtype.val (BoundaryPart.restIncl_seamHomeo_apply p z).symm, rfl⟩)
    have hone : ∀ z : Y.boundary, totalParts X (Sum.inl (Sum.inr (p'.seamHomeo z).1)) =
        totalParts X (Sum.inr (z, ⟨1, zero_le_one, le_rfl⟩)) := fun z =>
      Subtype.ext ((X.right_eq_collar_iff _ _).2
        ⟨congrArg Subtype.val (BoundaryPart.restIncl_seamHomeo_apply p' z).symm, rfl⟩)
    constructor
    · intro he
      rcases x with x | x <;> rcases y with y | y
      · exact Or.inl (congrArg Sum.inl (totalParts_inl_injective X he))
      · rcases hmix x y he with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
        exacts [Or.inr ⟨Sum.inl z, Or.inl ⟨rfl, rfl⟩⟩, Or.inr ⟨Sum.inr z, Or.inl ⟨rfl, rfl⟩⟩]
      · rcases hmix y x he.symm with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
        exacts [Or.inr ⟨Sum.inl z, Or.inr ⟨rfl, rfl⟩⟩, Or.inr ⟨Sum.inr z, Or.inr ⟨rfl, rfl⟩⟩]
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (X.collar_injective (congrArg Subtype.val he))
        exact Or.inl (congrArg Sum.inr (Prod.ext (Subtype.ext h₁) h₂))
    · rintro (rfl | ⟨q | q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      exacts [rfl, hzero q, (hzero q).symm, hone q, (hone q).symm]

/-- Values on the rests that restrict to `d`, with the product field on the side, assemble to a
field on the boundary of the collared gluing. -/
theorem exists_totalBoundary {N : ℕ} (S : SystemOfFields N) : ∀ {k : ℕ} {M M' : Manifold (k + 1)}
    {Y : Manifold k} {p : BoundaryPart M Y} {p' : BoundaryPart M' Y} (X : CollaredGluing p p')
    (hk : k ≤ N) (d : S.BoundaryValue Y) (c : S.Field p.rest) (c' : S.Field p'.rest),
    p.Restricts d c → p'.Restricts d c' →
      ∃ e, S.Assembles (totalParts X)
        (S.sumEquiv _ _ (S.sumEquiv p.rest p'.rest (c, c'),
          S.sideField Y hk d (zero_lt_one' ℝ))) e
  | 0, _, _, Y, p, p', X, _, _, _, _, _, _ => by
    have : IsEmpty (Y.side (zero_lt_one' ℝ)) := inferInstanceAs (IsEmpty (↥Y.rim × _))
    refine ⟨_, SystemOfFields.Assembles.homeo (Manifold.homeoOfBijective _
      (continuous_totalParts X) ⟨?_, totalParts_surjective X⟩) _⟩
    rintro (x | x) (y | y) he
    exacts [congrArg Sum.inl (totalParts_inl_injective X he), isEmptyElim y, isEmptyElim x,
      isEmptyElim x]
  | m + 1, _, _, Y, p, p', X, hk, d, c, c', hc, hc' => by
    let B := Y.boundary
    let e₀ := B.endsHomeo (zero_lt_one' ℝ) (Manifold.rim_boundary Y)
    let j₁ : B.sum B ≃ₜ (p.rest.sum p'.rest).boundary :=
      ((p.seamHomeo : B ≃ₜ p.rest.boundary).sumCongr (p'.seamHomeo : B ≃ₜ p'.rest.boundary) :
          B.sum B ≃ₜ p.rest.boundary.sum p'.rest.boundary).trans
        (Manifold.boundarySum p.rest p'.rest)
    let j : (B.sum B).sum (B.sum B) ≃ₜ
        ((p.rest.sum p'.rest).sum (Y.side (zero_lt_one' ℝ))).boundary :=
      (j₁.sumCongr e₀ : (B.sum B).sum (B.sum B) ≃ₜ
          (p.rest.sum p'.rest).boundary.sum (Y.side (zero_lt_one' ℝ)).boundary).trans
        (Manifold.boundarySum (p.rest.sum p'.rest) (Y.side (zero_lt_one' ℝ)))
    have hside : S.bd (S.sideField Y hk d (zero_lt_one' ℝ)) =
        S.map e₀ (S.sumEquiv B B (d, d)) :=
      S.bd_map_prod B hk (Manifold.rim_boundary Y) d (zero_lt_one' ℝ)
    have hval : S.map j (S.sumEquiv _ _ (S.sumEquiv B B (d, d), S.sumEquiv B B (d, d))) =
        S.bd (S.sumEquiv _ _ (S.sumEquiv p.rest p'.rest (c, c'),
          S.sideField Y hk d (zero_lt_one' ℝ))) := by
      rw [S.bd_sumEquiv, S.bd_sumEquiv, hside, ← hc, ← hc']
      refine (S.map_trans _ _ _).trans (congrArg _ ?_)
      refine (S.map_sumEquiv (Y' := (Y.side (zero_lt_one' ℝ)).boundary) j₁ e₀ _ _).trans
        (congrArg (S.sumEquiv _ _) (Prod.ext ?_ rfl))
      refine (S.map_trans _ _ _).trans (congrArg _ ?_)
      exact S.map_sumEquiv (X' := p.rest.boundary) (Y' := p'.rest.boundary)
        p.seamHomeo p'.seamHomeo d d
    obtain ⟨w, -, hw⟩ := S.exists_glue_of_seams (totalCorners X) (Nat.le_of_succ_le hk) j
      (fun q => Subtype.ext (by rcases q with (q | q) | (q | q) <;> rfl)) _ hval.symm
    exact ⟨w, hw⟩

/-- Product fields below and above a level join to the product field on the whole side. -/
theorem assembles_sideJoin {N : ℕ} (S : SystemOfFields N) {k : ℕ} (Y : Manifold k) (hk : k ≤ N)
    (d : S.BoundaryValue Y) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    S.Assembles (sideJoin h0 h1 Y)
      (S.sumEquiv _ _ (S.sideField Y hk d h0, S.sideField Y hk d (sub_pos.2 h1)))
      (S.sideField Y hk d (zero_lt_one' ℝ)) := by
  let fl := Y.sideFlip (sub_pos.2 h1) h1 (sub_sub_cancel 1 t).symm (sub_zero 1).symm
  have h₁ := SystemOfFields.Assembles.homeo (S := S)
    (Manifold.sumMap (Homeomorph.refl (Y.side h0)) fl)
    (S.sumEquiv _ _ (S.sideField Y hk d h0, S.sideField Y hk d (sub_pos.2 h1)))
  rw [show S.map (Manifold.sumMap (Homeomorph.refl (Y.side h0)) fl) _ =
      S.sumEquiv _ _ (S.sideField Y hk d h0, S.sideField Y hk d h1) from
    (S.map_sumEquiv _ _ _ _).trans (congrArg _ (Prod.ext (S.map_refl _ _)
      (S.map_sideField Y hk d (sub_pos.2 h1) h1 fl fun _ => rfl)))] at h₁
  exact (h₁.comp (S.assembles_side Y hk d h0 h1)).congr_map fun q => by
    rcases q with q | q <;> rfl

section Fields

variable {n : ℕ} (S : SystemOfFields (n + 1)) {M M' : Manifold (n + 1)} {Y : Manifold n}
  {p : BoundaryPart M Y} {p' : BoundaryPart M' Y}

/-- The boundary value of the whole collared gluing: `cM` and `cM'` on the rests and the product
field of `d` on the side. -/
def totalField (X : CollaredGluing p p') {d : S.BoundaryValue Y} {cM : S.Field p.rest}
    {cM' : S.Field p'.rest} (hM : p.Restricts d cM) (hM' : p'.Restricts d cM') :
    S.Field X.total.boundary :=
  Classical.choose (p := fun e => S.Assembles (totalParts X)
      (S.sumEquiv _ _ (S.sumEquiv p.rest p'.rest (cM, cM'),
        S.sideField Y n.le_succ d (zero_lt_one' ℝ))) e)
    (exists_totalBoundary S X n.le_succ d cM cM' hM hM')

variable (X : CollaredGluing p p') {d : S.BoundaryValue Y} {cM : S.Field p.rest}
  {cM' : S.Field p'.rest} (hM : p.Restricts d cM) (hM' : p'.Restricts d cM')

/-- The boundary value of the whole is assembled from the rests and the side. -/
theorem assembles_totalField : S.Assembles (totalParts X)
    (S.sumEquiv _ _ (S.sumEquiv p.rest p'.rest (cM, cM'),
      S.sideField Y n.le_succ d (zero_lt_one' ℝ))) (totalField S X hM hM') :=
  (exists_totalBoundary S X n.le_succ d cM cM' hM hM').choose_spec

/-- The boundary values of the parts below and above a level, with a common value on the level,
are cut open from the boundary value of the whole. -/
theorem gluesTo_total {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (a : S.EndField Y d) :
    S.GluesTo (totalGlue X h0 h1)
      (SystemOfFields.sumBoundary (S.lowerField X hM h0 h1 a)
        (S.lowerField X.symm hM' (sub_pos.2 h1) (sub_lt_self 1 h0) a))
      (totalField S X hM hM') := by
  have h₂ := SystemOfFields.Assembles.homeo (S := S)
    (Manifold.sumMap (Manifold.swap Y p'.rest) (Homeomorph.refl (Y.side (sub_pos.2 h1))))
    (S.sumEquiv _ _ (S.sumEquiv Y p'.rest (a.1, cM'), S.sideField Y n.le_succ d (sub_pos.2 h1)))
  rw [show S.map (Manifold.sumMap (Manifold.swap Y p'.rest)
      (Homeomorph.refl (Y.side (sub_pos.2 h1)))) _ =
      S.sumEquiv _ _ (S.sumEquiv p'.rest Y (cM', a.1),
        S.sideField Y n.le_succ d (sub_pos.2 h1)) from
    (S.map_sumEquiv _ _ _ _).trans
      (congrArg _ (Prod.ext (S.map_sumComm Y p'.rest a.1 cM') (S.map_refl _ _)))] at h₂
  exact S.exists_cutOpen_of_parts (totalGlue X h0 h1)
    (S.assembles_lowerField X hM h0 h1 a)
    (h₂.comp (S.assembles_lowerField X.symm hM' (sub_pos.2 h1) (sub_lt_self 1 h0) a))
    (assembles_totalField S X hM hM') (assembles_sideJoin S Y n.le_succ d h0 h1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end Fields

end FieldTheoryResults.BlobGluing

end
