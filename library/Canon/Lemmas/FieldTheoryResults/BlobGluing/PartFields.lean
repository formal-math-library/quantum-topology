/-
Fields on the parts of a boundary cut along the rim of a seam.
-/
import Canon.Lemmas.FieldTheoryResults.BlobGluing.EndShape
import Canon.Lemmas.ChainFactorization.Gluing.CylinderMaps

/-!
# Fields on the parts of a boundary

A part `Y` of the boundary of `P` and its rest meet along the rim of `Y`.  Fields on them glue
exactly if they restrict to one field on that rim, and the same holds for the two rests of a
manifold glued along `Y`.  For a seam with a side, the field of the outer part and the product
field on the side glue to a field on the rest.

## Main results

* `FieldTheoryResults.BlobGluing.exists_partSequence`: gluing a field on `Y` to one on the rest.
* `FieldTheoryResults.BlobGluing.exists_restsSequence`: gluing fields on the two rests.
-/

open Set Topology BlobComplex

noncomputable section

namespace FieldTheoryResults.BlobGluing

/-- The part and the rest, mapped to the boundary. -/
def partMap {k : ℕ} {P : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart P Y) :
    C(Y.sum p.rest, P.boundary) :=
  ⟨Sum.elim p.incl p.restIncl, continuous_sumElim.2 ⟨p.incl.continuous, p.restIncl.continuous⟩⟩

/-- The part and the rest cover the boundary. -/
theorem partMap_surjective {k : ℕ} {P : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart P Y) : Function.Surjective (partMap p) := fun x =>
  (p.mem_range_or x).elim (fun ⟨y, hy⟩ => ⟨Sum.inl y, hy⟩) fun ⟨a, ha⟩ => ⟨Sum.inr a, ha⟩

/-- Where the part meets the rest. -/
theorem partMap_eq_iff {k : ℕ} {P : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart P Y)
    (u v : Y.sum p.rest) : partMap p u = partMap p v ↔ u = v ∨ ∃ b : Y.rim,
      (u = Sum.inl b.1 ∧ v = Sum.inr (p.seamHomeo b).1) ∨
        (u = Sum.inr (p.seamHomeo b).1 ∧ v = Sum.inl b.1) := by
  have key : ∀ y a, p.incl y = p.restIncl a →
      ∃ b : Y.rim, y = b.1 ∧ a = (p.seamHomeo b).1 := fun y a e => by
    refine ⟨⟨y, (p.incl_mem_range_restIncl_iff y).1 ⟨a, e.symm⟩⟩, rfl, p.restIncl_injective ?_⟩
    rw [BoundaryPart.restIncl_seamHomeo_apply]
    exact e.symm
  constructor
  · intro e
    rcases u with y | a <;> rcases v with y' | a'
    · exact Or.inl (congrArg Sum.inl (p.incl_injective e))
    · obtain ⟨b, rfl, rfl⟩ := key y a' e
      exact Or.inr ⟨b, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨b, rfl, rfl⟩ := key y' a e.symm
      exact Or.inr ⟨b, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl (congrArg Sum.inr (p.restIncl_injective e))
  · rintro (rfl | ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [rfl, (BoundaryPart.restIncl_seamHomeo_apply p b).symm,
      BoundaryPart.restIncl_seamHomeo_apply p b]

/-- The gluing of the part and the rest along the rim of the part. -/
def partGluing {k : ℕ} {P : Manifold (k + 2)} {Y : Manifold (k + 1)} (p : BoundaryPart P Y) :
    Gluing (Y.sum p.rest) P.boundary where
  seam := Y.boundary
  fst := ⟨fun b => ⟨Sum.inl b.1, (Manifold.inl_mem_boundarySet _).2 b.2⟩,
    (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
  snd := ⟨fun b => ⟨Sum.inr (p.seamHomeo b).1,
      (Manifold.inr_mem_boundarySet _).2 (p.seamHomeo b).2⟩,
    (continuous_inr.comp (continuous_subtype_val.comp p.seamHomeo.continuous)).subtype_mk _⟩
  fst_injective _ _ e := Subtype.ext (Sum.inl.inj (congrArg Subtype.val e))
  snd_injective _ _ e := p.seamHomeo.injective
    (Subtype.ext (Sum.inr.inj (congrArg Subtype.val e)))
  disjoint_range := disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hy⟩ =>
    Sum.inl_ne_inr (congrArg Subtype.val (hx.trans hy.symm))
  proj := partMap p
  proj_surjective := partMap_surjective p
  proj_eq_iff := partMap_eq_iff p

variable {N : ℕ} (S : SystemOfFields N)

/-- A field on `Y` glues to one on the rest that restricts to `δ` exactly if it restricts to
`δ` itself. -/
theorem exists_partSequence : ∀ {k : ℕ} (_ : k ≤ N) {P : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart P Y) (δ : S.BoundaryValue Y) (cP : S.Field p.rest), p.Restricts δ cP →
    ∃ h : GluingSequence (Y.sum p.rest) P.boundary, (∀ u, h.proj u = partMap p u) ∧
      ∀ e, (S.HasBoundary e δ → (S.glueAlong h (S.sumEquiv _ _ (e, cP))).isSome) ∧
        ∀ c, S.glueAlong h (S.sumEquiv _ _ (e, cP)) = some c → S.HasBoundary e δ
  | 0, _, _, Y, p, _, _, _ => ⟨.homeo (Manifold.homeoOfBijective _ (partMap p).continuous
      ⟨fun u v e => ((partMap_eq_iff p u v).1 e).resolve_right fun ⟨b, _⟩ => isEmptyElim b,
        partMap_surjective p⟩), fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ _ => trivial⟩⟩
  | m + 1, hk, _, Y, p, δ, cP, hp => by
    let j : Y.boundary.sum Y.boundary ≃ₜ (Y.sum p.rest).boundary :=
      ((Homeomorph.refl Y.boundary).sumCongr (p.seamHomeo : Y.boundary ≃ₜ p.rest.boundary) :
        Y.boundary.sum Y.boundary ≃ₜ Y.boundary.sum p.rest.boundary).trans
          (Manifold.boundarySum Y p.rest)
    have hj : ∀ u, j u = (partGluing p).seams u := fun u => Subtype.ext (by
      rcases u with u | u <;> rfl)
    have hval : ∀ (e : S.Field Y) (ε : S.BoundaryValue Y),
        S.map j (S.sumEquiv _ _ (ε, ε)) = S.map (Manifold.boundarySum Y p.rest)
          (S.sumEquiv _ _ (ε, S.map (p.seamHomeo : Y.boundary ≃ₜ p.rest.boundary) ε)) :=
      fun e ε => (S.map_trans _ _ _).trans (congrArg (S.map _)
        ((S.map_sumEquiv _ _ _ _).trans
          (congrArg (S.sumEquiv _ _) (Prod.ext (S.map_refl _ _) rfl))))
    refine ⟨.glue (partGluing p) (.homeo (Homeomorph.refl _)), fun _ => rfl,
      fun e => ⟨fun he => ?_, fun c hc => ?_⟩⟩
    · have hbd : S.bd (S.sumEquiv _ _ (e, cP)) = S.map j (S.sumEquiv _ _ (δ, δ)) := by
        rw [hval e δ, S.bd_sumEquiv, show S.bd e = δ from he,
          show S.map (p.seamHomeo : Y.boundary ≃ₜ p.rest.boundary) δ = S.bd cP from hp]
      obtain ⟨w, hw, -⟩ :=
        S.exists_glue_of_seams (partGluing p) (by omega) j hj δ hbd
      exact Option.isSome_iff_exists.2 ⟨w,
        Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl _ w)⟩⟩
    · obtain ⟨w, hw, -⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨r⟩ := S.nonempty_unique_field (Manifold.none m) (by omega) inferInstance
      obtain ⟨ε, r', hε⟩ := S.exists_split_of_isSome_glue (partGluing p) (Manifold.none m)
        (.homeo ((Manifold.sumNone _).trans j)) (fun u => hj u) (fun q => q.elim) _
        (Option.isSome_iff_exists.2 ⟨w, hw⟩)
      obtain rfl : r' = r.default := r.uniq _
      replace hε := (S.map_trans _ _ _).symm.trans (Option.some.inj hε)
      rw [show S.map (Manifold.sumNone _) _ = _ from S.map_sumNone _ _ _ r.uniq] at hε
      replace hε := (hval e ε).symm.trans (hε.trans (S.bd_sumEquiv _ _ e cP))
      obtain ⟨h₁, h₂⟩ :=
        Prod.ext_iff.1 ((S.sumEquiv _ _).injective ((S.map _).injective hε))
      have h₃ : ε = δ := (S.map _).injective (h₂.trans hp.symm)
      exact h₁.symm.trans h₃

/-- Where the two rests of a glued manifold go. -/
def restsTo {k : ℕ} {P Q : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart P Y}
    {q : BoundaryPart Q Y} (W : p.GluedAlong q)
    (hb : W.total.boundarySet = range (BoundaryPart.restsMap W)) :
    C(p.rest.sum q.rest, W.total.boundary) :=
  ⟨fun r => ⟨BoundaryPart.restsMap W r, hb.ge ⟨r, rfl⟩⟩,
    (BoundaryPart.restsMap W).continuous.subtype_mk _⟩

/-- The rests cover the boundary of a glued manifold. -/
theorem restsTo_surjective {k : ℕ} {P Q : Manifold (k + 1)} {Y : Manifold k}
    {p : BoundaryPart P Y} {q : BoundaryPart Q Y} (W : p.GluedAlong q)
    (hb : W.total.boundarySet = range (BoundaryPart.restsMap W)) :
    Function.Surjective (restsTo W hb) := fun z =>
  (hb.le z.2).imp fun _ h => Subtype.ext h

/-- One decomposition glues all pairs of fields on the two rests that restrict to one field on the
rim. -/
theorem exists_restsSequence : ∀ {k : ℕ} (_ : k ≤ N) {P Q : Manifold (k + 1)} {Y : Manifold k}
    {p : BoundaryPart P Y} {q : BoundaryPart Q Y} (W : p.GluedAlong q)
    (hb : W.total.boundarySet = range (BoundaryPart.restsMap W)),
    ∃ h : GluingSequence (p.rest.sum q.rest) W.total.boundary,
      (∀ u, h.proj u = restsTo W hb u) ∧
        ∀ (δ : S.BoundaryValue Y) (cP : S.Field p.rest) (cQ : S.Field q.rest),
          p.Restricts δ cP → q.Restricts δ cQ →
            ∃ c, S.glueAlong h (S.sumEquiv _ _ (cP, cQ)) = some c
  | 0, _, _, _, Y, p, q, W, hb => ⟨.homeo
      (Manifold.homeoOfBijective _ (restsTo W hb).continuous
        ⟨fun u v e => ((BoundaryPart.restsMap_eq_iff W u v).1
          (congrArg Subtype.val e)).resolve_right fun ⟨b, _⟩ => isEmptyElim b,
          restsTo_surjective W hb⟩), fun _ => rfl, fun _ _ _ _ _ => ⟨_, rfl⟩⟩
  | m + 1, hk, _, _, Y, p, q, W, hb => by
    let g : Gluing (p.rest.sum q.rest) W.total.boundary :=
      { seam := Y.boundary
        fst := ⟨fun b => ⟨Sum.inl (p.seamHomeo b).1,
            (Manifold.inl_mem_boundarySet _).2 (p.seamHomeo b).2⟩,
          (continuous_inl.comp (continuous_subtype_val.comp p.seamHomeo.continuous)).subtype_mk _⟩
        snd := ⟨fun b => ⟨Sum.inr (q.seamHomeo b).1,
            (Manifold.inr_mem_boundarySet _).2 (q.seamHomeo b).2⟩,
          (continuous_inr.comp (continuous_subtype_val.comp q.seamHomeo.continuous)).subtype_mk _⟩
        fst_injective := fun a b e => p.seamHomeo.injective
          (Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)))
        snd_injective := fun a b e => q.seamHomeo.injective
          (Subtype.ext (Sum.inr.inj (congrArg Subtype.val e)))
        disjoint_range := disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hy⟩ =>
          Sum.inl_ne_inr (congrArg Subtype.val (hx.trans hy.symm))
        proj := restsTo W hb
        proj_surjective := restsTo_surjective W hb
        proj_eq_iff := fun u v => Subtype.ext_iff.trans (BoundaryPart.restsMap_eq_iff W u v) }
    let j : Y.boundary.sum Y.boundary ≃ₜ (p.rest.sum q.rest).boundary :=
      ((p.seamHomeo : Y.boundary ≃ₜ p.rest.boundary).sumCongr
          (q.seamHomeo : Y.boundary ≃ₜ q.rest.boundary) :
        Y.boundary.sum Y.boundary ≃ₜ p.rest.boundary.sum q.rest.boundary).trans
          (Manifold.boundarySum p.rest q.rest)
    refine ⟨.glue g (.homeo (Homeomorph.refl _)), fun _ => rfl, fun δ cP cQ hp hq => ?_⟩
    have hbd : S.bd (S.sumEquiv _ _ (cP, cQ)) = S.map j (S.sumEquiv _ _ (δ, δ)) :=
      (S.bd_sumEquiv _ _ _ _).trans (((S.map_trans _ _ _).trans (congrArg (S.map _)
        ((S.map_sumEquiv _ _ _ _).trans (congrArg (S.sumEquiv _ _)
          (Prod.ext (y := (S.bd cP, S.bd cQ)) hp hq))))).symm)
    obtain ⟨w, hw, -⟩ := S.exists_glue_of_seams g (by omega) j
      (fun u => Subtype.ext (by rcases u with u | u <;> rfl)) δ hbd
    exact ⟨w, Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl _ w)⟩⟩

/-- The field `a` on `A` takes the value `d`, carried along `γ`, on its rim. -/
def CornerValue : ∀ {k : ℕ} {Y A : Manifold k}, (↥Y.rim ≃ₜ ↥A.rim) → S.BoundaryValue Y →
    S.Field A → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, Y, A, γ, d, a => S.map (γ : Y.boundary ≃ₜ A.boundary) d = S.bd a

end FieldTheoryResults.BlobGluing

end
