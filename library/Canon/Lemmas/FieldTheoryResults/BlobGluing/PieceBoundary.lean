/-
The boundary values of the pieces of a glued field.
-/
import Canon.Lemmas.FieldTheoryResults.BlobGluing.PartFields
import Canon.Lemmas.ChainFactorization.Gluing.PartsGluing

/-!
# Boundary values of pieces

Two pieces, each with an outer part and a product side, are glued along their ends.  If a field
on the result has as boundary value the outer values and the product side, then the pieces of any
splitting of it have the outer values, the product sides and one field on the common end, which
restricts to the value of the side.

## Main results

* `FieldTheoryResults.BlobGluing.EndShape.exists_capField`: the field on the outer part with the side.
* `FieldTheoryResults.BlobGluing.exists_bd_of_glue`: splittings along a part and their rests.
-/

open Set Topology BlobComplex

noncomputable section

namespace FieldTheoryResults.BlobGluing

variable {N : ℕ} (S : SystemOfFields (N + 1))

/-- The ends of the side of a cylinder in a chosen order, with the value of the product field. -/
theorem exists_sideEnds {m : ℕ} {Y : Manifold (m + 1)} (hk : m + 1 ≤ N + 1)
    (d : S.BoundaryValue Y) {r s : ℝ} (h : r < s) (u v : Icc r s)
    (he : ((u : ℝ) = r ∧ (v : ℝ) = s) ∨ ((u : ℝ) = s ∧ (v : ℝ) = r)) :
    ∃ j : Y.boundary.sum Y.boundary ≃ₜ (Y.side h).boundary,
      (∀ b, (j (Sum.inl b)).1 = (b, u)) ∧ (∀ b, (j (Sum.inr b)).1 = (b, v)) ∧
        S.bd (S.sideField Y hk d h) = S.map j (S.sumEquiv _ _ (d, d)) := by
  let j₀ : Y.boundary.sum Y.boundary ≃ₜ (Y.side h).boundary :=
    Y.boundary.endsHomeo h (Manifold.rim_boundary Y)
  have hside : S.bd (S.sideField Y hk d h) = S.map j₀ (S.sumEquiv _ _ (d, d)) :=
    S.bd_map_prod Y.boundary hk (Manifold.rim_boundary Y) d h
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨j₀, fun b => Prod.ext rfl (Subtype.ext h₁.symm),
      fun b => Prod.ext rfl (Subtype.ext h₂.symm), hside⟩
  · refine ⟨(Manifold.swap Y.boundary Y.boundary).trans j₀,
      fun b => Prod.ext rfl (Subtype.ext h₁.symm),
      fun b => Prod.ext rfl (Subtype.ext h₂.symm), hside.trans ?_⟩
    exact ((S.map_trans _ _ _).trans (congrArg (S.map j₀) (S.map_sumComm _ _ d d))).symm

namespace EndShape

/-- The field on the outer part and the product field on the side glue to a field on the rest,
whose value on the rim is that of the side. -/
theorem exists_capField : ∀ {k : ℕ} (hk : k ≤ N + 1) {P : Manifold (k + 1)} {Y A : Manifold k}
    {r s : ℝ} {h : r < s} (σ : EndShape P Y A h) (d : S.BoundaryValue Y) (a : S.Field A),
    CornerValue S σ.corner d a → ∃ cP, S.Assembles σ.capMap
      (S.sumEquiv _ _ (a, S.sideField Y hk d h)) cP ∧ σ.part.Restricts d cP
  | 0, _, _, Y, _, _, _, _, σ, _, _, _ => ⟨_, SystemOfFields.Assembles.homeo
      (Manifold.homeoOfBijective _ σ.capMap.continuous
        ⟨fun u v e => ((σ.capMap_eq_iff u v).1 e).resolve_right fun ⟨b, _⟩ => isEmptyElim b,
          σ.capMap_surjective⟩) _, trivial⟩
  | m + 1, hk, _, Y, A, r, s, h, σ, d, a, ha => by
    let B := Y.boundary
    obtain ⟨j₀, hfar, hnear, hside⟩ := exists_sideEnds S hk d h σ.far σ.near
      (σ.ends.imp And.symm And.symm)
    let γ : B ≃ₜ A.boundary := σ.corner
    let g : Gluing (A.sum (Y.side h)) σ.rest :=
      { seam := B
        fst := ⟨fun b => ⟨Sum.inl (γ b).1, (Manifold.inl_mem_boundarySet _).2 (γ b).2⟩,
          (continuous_inl.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
        snd := ⟨fun b => ⟨Sum.inr (j₀ (Sum.inl b)).1,
            (Manifold.inr_mem_boundarySet (X := A) (Y := Y.side h) _).2 (j₀ (Sum.inl b)).2⟩,
          (continuous_inr.comp (continuous_subtype_val.comp
            (j₀.continuous.comp continuous_inl))).subtype_mk _⟩
        fst_injective := fun x y e => γ.injective
          (Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)))
        snd_injective := fun x y e => Sum.inl.inj (j₀.injective
          (Subtype.ext (Sum.inr.inj (congrArg Subtype.val e))))
        disjoint_range := disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hy⟩ =>
          Sum.inl_ne_inr (congrArg Subtype.val (hx.trans hy.symm))
        proj := σ.capMap
        proj_surjective := σ.capMap_surjective
        proj_eq_iff := fun u v => by
          refine (σ.capMap_eq_iff u v).trans (or_congr Iff.rfl (exists_congr fun b => ?_))
          have e : (Sum.inr (b, σ.far) : A.sum (Y.side h)) = Sum.inr (j₀ (Sum.inl b)).1 :=
            congrArg Sum.inr (hfar b).symm
          exact or_congr (and_congr Iff.rfl (Iff.of_eq (congrArg (v = ·) e)))
            (and_congr (Iff.of_eq (congrArg (u = ·) e)) Iff.rfl) }
    let ν : B ≃ₜ σ.rest.boundary := σ.part.seamHomeo
    let j : (B.sum B).sum B ≃ₜ (A.sum (Y.side h)).boundary :=
      (Manifold.assoc B B B).trans ((γ.sumCongr j₀ :
        B.sum (B.sum B) ≃ₜ A.boundary.sum (Y.side h).boundary).trans
          (Manifold.boundarySum A (Y.side h)))
    let x := S.sumEquiv _ _ (a, S.sideField Y hk d h)
    have hj : S.glueAlong (.homeo j) (S.sumEquiv _ B (S.sumEquiv B B (d, d), d)) =
        some (S.bd x) := by
      refine congrArg some ((S.map_trans _ _ _).trans ((congrArg (S.map _)
        (S.map_sumAssoc B B B d d d)).trans ((S.map_trans _ _ _).trans ?_)))
      rw [show S.bd x = _ from S.bd_sumEquiv _ _ a (S.sideField Y hk d h), hside]
      exact congrArg (S.map _) ((S.map_sumEquiv γ j₀ _ _).trans
        (congrArg (S.sumEquiv _ _) (Prod.ext (y := (S.bd a, S.map j₀ _)) ha rfl)))
    have hseams : ∀ u, (GluingSequence.homeo j).proj (Sum.inl u) = g.seams u := fun u =>
      Subtype.ext (by rcases u with u | u <;> rfl)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (S.isSome_glue g B (.homeo j) hseams x d d hj)
    have hν : S.glueAlong (.homeo ν) d = some (S.bd w) := by
      refine S.bd_glue g B (.homeo j) (.homeo ν) hseams (fun b => ?_) x w d d hj hw
      refine Subtype.ext ?_
      refine (BoundaryPart.restIncl_seamHomeo_apply σ.part b).trans ((σ.side_near b).symm.trans ?_)
      exact congrArg σ.side (hnear b).symm
    exact ⟨w, ⟨.glue g (.homeo (Homeomorph.refl _)), fun _ => rfl,
      Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl _ w)⟩⟩, Option.some.inj hν⟩

/-- The end, the outer part and the side, from the end and the rest. -/
theorem assembles_parts {k : ℕ} (hk : k ≤ N + 1) {P : Manifold (k + 1)} {Y A : Manifold k}
    {r s : ℝ} {h : r < s} (σ : EndShape P Y A h) {d : S.BoundaryValue Y} {a : S.Field A}
    {cP : S.Field σ.rest} {e : S.Field Y} {c : S.Field P.boundary}
    (hcap : S.Assembles σ.capMap (S.sumEquiv _ _ (a, S.sideField Y hk d h)) cP)
    (hc : S.Assembles (partMap σ.part) (S.sumEquiv _ _ (e, cP)) c) :
    S.Assembles σ.parts (S.sumEquiv _ _ (S.sumEquiv _ _ (a, e), S.sideField Y hk d h)) c := by
  have h₁ := SystemOfFields.Assembles.homeo (S := S)
    ((Manifold.sumMap (Manifold.swap A Y) (Homeomorph.refl (Y.side h))).trans
      (Manifold.assoc Y A (Y.side h)))
    (S.sumEquiv _ _ (S.sumEquiv _ _ (a, e), S.sideField Y hk d h))
  rw [show S.map ((Manifold.sumMap (Manifold.swap A Y) (Homeomorph.refl (Y.side h))).trans
      (Manifold.assoc Y A (Y.side h))) _ =
      S.sumEquiv _ _ (e, S.sumEquiv A (Y.side h) (a, S.sideField Y hk d h)) from
    (S.map_trans _ _ _).trans ((congrArg (S.map _) ((S.map_sumEquiv _ _ _ _).trans
      (congrArg (S.sumEquiv _ _) (Prod.ext (y := (S.sumEquiv Y A (e, a), _))
        (S.map_sumComm A Y a e) (S.map_refl _ _))))).trans (S.map_sumAssoc _ _ _ e a _))] at h₁
  have hid := SystemOfFields.Assembles.homeo (S := S) (Homeomorph.refl Y) e
  rw [S.map_refl] at hid
  refine ((h₁.comp (hid.sum hcap)).comp hc).congr_map fun u => ?_
  rcases u with (u | u) | u <;> rfl

end EndShape

/-- The exchange of the two middle parts, on fields. -/
theorem map_shuffle {k : ℕ} {A B C D : Manifold k} (a : S.Field A) (b : S.Field B)
    (c : S.Field C) (d : S.Field D) :
    S.map (Manifold.shuffle A B C D)
        (S.sumEquiv (A.sum B) (C.sum D) (S.sumEquiv A B (a, b), S.sumEquiv C D (c, d))) =
      S.sumEquiv (A.sum C) (B.sum D) (S.sumEquiv A C (a, c), S.sumEquiv B D (b, d)) :=
  (SystemOfFields.Assembles.homeo _ _).unique (S.assembles_shuffle a b c d)

/-- The two parts and their rests, mapped to the boundary of the disjoint union. -/
def cutSequence {k : ℕ} {P Q : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart P Y}
    {q : BoundaryPart Q Y} (hP : GluingSequence (Y.sum p.rest) P.boundary)
    (hQ : GluingSequence (Y.sum q.rest) Q.boundary) :
    GluingSequence ((Y.sum Y).sum (p.rest.sum q.rest)) (P.sum Q).boundary :=
  ((GluingSequence.homeo (Manifold.shuffle _ _ _ _)).append (hP.sum hQ)).append
    (.homeo (Manifold.boundarySum P Q))

/-- The map of `cutSequence`. -/
theorem proj_cutSequence {k : ℕ} {P Q : Manifold (k + 1)} {Y : Manifold k}
    {p : BoundaryPart P Y} {q : BoundaryPart Q Y}
    {hP : GluingSequence (Y.sum p.rest) P.boundary}
    {hQ : GluingSequence (Y.sum q.rest) Q.boundary} (hp : ∀ u, hP.proj u = partMap p u)
    (hq : ∀ u, hQ.proj u = partMap q u) (u : (Y.sum Y).sum (p.rest.sum q.rest)) :
    (cutSequence hP hQ).proj u = Manifold.boundarySum P Q
      (Sum.map (partMap p) (partMap q) (Manifold.shuffle Y Y p.rest q.rest u)) := by
  refine (GluingSequence.proj_append _ _ _).trans (congrArg (Manifold.boundarySum P Q) ?_)
  refine (GluingSequence.proj_append _ _ _).trans ((GluingSequence.proj_sum _ _ _).trans ?_)
  rw [show (hP.proj : Y.sum p.rest → P.boundary) = partMap p from funext hp,
    show (hQ.proj : Y.sum q.rest → Q.boundary) = partMap q from funext hq]
  rfl

/-- The seams of a gluing of two parts begin `cutSequence`. -/
theorem cutSequence_seams {k : ℕ} {P Q Z : Manifold (k + 1)} {g : Gluing (P.sum Q) Z}
    {p : BoundaryPart P g.seam} {q : BoundaryPart Q g.seam}
    (hfst : ∀ y, (g.fst y).1 = Sum.inl (p.incl y).1)
    (hsnd : ∀ y, (g.snd y).1 = Sum.inr (q.incl y).1)
    {hP : GluingSequence (g.seam.sum p.rest) P.boundary}
    {hQ : GluingSequence (g.seam.sum q.rest) Q.boundary} (hp : ∀ u, hP.proj u = partMap p u)
    (hq : ∀ u, hQ.proj u = partMap q u) (u : g.seam.sum g.seam) :
    (cutSequence hP hQ).proj (Sum.inl u) = g.seams u := by
  refine (proj_cutSequence hp hq _).trans ?_
  rcases u with u | u
  exacts [Subtype.ext (hfst u).symm, Subtype.ext (hsnd u).symm]

/-- The rests end `cutSequence`. -/
theorem cutSequence_rests {k : ℕ} {P Q : Manifold (k + 1)} {Y : Manifold k}
    {p : BoundaryPart P Y} {q : BoundaryPart Q Y}
    {hP : GluingSequence (Y.sum p.rest) P.boundary}
    {hQ : GluingSequence (Y.sum q.rest) Q.boundary} (hp : ∀ u, hP.proj u = partMap p u)
    (hq : ∀ u, hQ.proj u = partMap q u) (u : p.rest.sum q.rest) :
    ((cutSequence hP hQ).proj (Sum.inr u)).1 =
      Sum.map (fun a => (p.restIncl a).1) (fun a => (q.restIncl a).1) u := by
  refine (congrArg Subtype.val (proj_cutSequence hp hq _)).trans ?_
  rcases u with u | u <;> rfl

/-- If a glued field restricts on the boundary to fields on the two rests, its pieces restrict
to these and to one field on the seam, which restricts to the same value on the rim. -/
theorem exists_bd_of_glue {k : ℕ} (hk : k ≤ N + 1) {P Q Z : Manifold (k + 1)}
    (g : Gluing (P.sum Q) Z) (p : BoundaryPart P g.seam) (q : BoundaryPart Q g.seam)
    (hfst : ∀ y, (g.fst y).1 = Sum.inl (p.incl y).1)
    (hsnd : ∀ y, (g.snd y).1 = Sum.inr (q.incl y).1)
    {fR : p.rest.sum q.rest → Z.boundary}
    (hR : ∀ u, (fR u).1 = g.proj (Sum.map (fun a => (p.restIncl a).1)
      (fun a => (q.restIncl a).1) u))
    {δ : S.BoundaryValue g.seam} {cP : S.Field p.rest} {cQ : S.Field q.rest}
    (hp : p.Restricts δ cP) (hq : q.Restricts δ cQ) {x : S.Field P} {y : S.Field Q}
    {w : S.Field Z} (hxy : S.glue g (S.sumEquiv P Q (x, y)) = some w)
    (hw : S.Assembles fR (S.sumEquiv _ _ (cP, cQ)) (S.bd w)) :
    ∃ e, S.HasBoundary e δ ∧ S.Assembles (partMap p) (S.sumEquiv _ _ (e, cP)) (S.bd x) ∧
      S.Assembles (partMap q) (S.sumEquiv _ _ (e, cQ)) (S.bd y) := by
  obtain ⟨hP, hPproj, hPval⟩ := exists_partSequence S hk p δ cP hp
  obtain ⟨hQ, hQproj, hQval⟩ := exists_partSequence S hk q δ cQ hq
  obtain ⟨h', hproj', hval'⟩ := hw
  let h := cutSequence hP hQ
  have hproj := fun u => proj_cutSequence hPproj hQproj u
  have hseams := fun u => cutSequence_seams hfst hsnd hPproj hQproj u
  have hinj : Function.Injective fun u => h.proj (Sum.inr u) := fun u v e => by
    have e := (Manifold.boundarySum P Q).injective ((hproj _).symm.trans (e.trans (hproj _)))
    rcases u with u | u <;> rcases v with v | v
    · exact congrArg Sum.inl (p.restIncl_injective (Sum.inl.inj e))
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · exact congrArg Sum.inr (q.restIncl_injective (Sum.inr.inj e))
  obtain ⟨e, r, her⟩ := S.exists_split_of_isSome_glue g _ h hseams hinj _
    (Option.isSome_iff_exists.2 ⟨w, hxy⟩)
  obtain ⟨⟨rP, rQ⟩, rfl⟩ := (S.sumEquiv p.rest q.rest).surjective r
  have hr' := S.bd_glue g _ h h' hseams (fun u => ?_) _ w e _ her hxy
  swap
  · refine (congrArg Subtype.val (hproj' u)).trans ((hR u).trans (congrArg g.proj ?_))
    refine Eq.trans ?_ (congrArg Subtype.val (hproj _)).symm
    rcases u with u | u <;> rfl
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
    ((S.sumEquiv p.rest q.rest).injective (S.glueAlong_inj h' hr' hval'))
  replace her : ((S.glueAlong (hP.sum hQ) (S.map (Manifold.shuffle _ _ _ _)
      (S.sumEquiv _ _ (S.sumEquiv _ _ (e, e), S.sumEquiv _ _ (rP, rQ))))).bind
        fun z => some (S.map (Manifold.boundarySum P Q) z)) =
      some (S.bd (S.sumEquiv P Q (x, y))) :=
    ((congrArg (fun o => Option.bind o _) (S.glueAlong_regroup _ _ _).symm).trans
      (S.glueAlong_append _ _ _).symm).trans her
  rw [map_shuffle, S.glueAlong_sum] at her
  obtain ⟨z, hz, hzb⟩ := Option.bind_eq_some_iff.1 her
  obtain ⟨u, hu, hz⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((S.sumEquiv _ _).injective ((S.map _).injective
    ((Option.some.inj hzb).trans (S.bd_sumEquiv P Q x y))))
  exact ⟨e, (hPval e).2 _ hu, ⟨hP, hPproj, hu⟩, ⟨hQ, hQproj, hv⟩⟩

end FieldTheoryResults.BlobGluing

end
