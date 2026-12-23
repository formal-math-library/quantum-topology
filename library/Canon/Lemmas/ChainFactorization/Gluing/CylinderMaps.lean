/-
Homeomorphisms of intervals and product fields on cylinders.
-/
import Canon.BlobComplex.BoundaryFields
import Canon.Lemmas.ChainFactorization.Gluing.Cap

/-!
# Homeomorphisms of intervals and product fields on cylinders

An increasing homeomorphism of intervals gives one of cylinders, which keeps their boundary
values.  The product field of a field on `Y` has that field on both ends and the product field on
the side as boundary value, is kept by homeomorphisms of cylinders and glues to product fields.

## Main results

* `BlobComplex.SystemOfFields.map_cylinderField`: cylinder maps keep boundary values.
* `BlobComplex.SystemOfFields.bd_productField`: the boundary value of a product field.
-/

open Set

noncomputable section

namespace BlobComplex

/-- An increasing homeomorphism keeps the lower end. -/
theorem orderIso_left {a b c e : ℝ} (h : a ≤ b) (h' : c ≤ e) (φ : Icc a b ≃o Icc c e) :
    (φ ⟨a, left_mem_Icc.2 h⟩ : ℝ) = c := by
  refine le_antisymm ?_ (φ ⟨a, left_mem_Icc.2 h⟩).2.1
  have := φ.monotone (show (⟨a, left_mem_Icc.2 h⟩ : Icc a b) ≤ φ.symm ⟨c, left_mem_Icc.2 h'⟩ from
    (φ.symm ⟨c, left_mem_Icc.2 h'⟩).2.1)
  rwa [φ.apply_symm_apply] at this

/-- An increasing homeomorphism keeps the upper end. -/
theorem orderIso_right {a b c e : ℝ} (h : a ≤ b) (h' : c ≤ e) (φ : Icc a b ≃o Icc c e) :
    (φ ⟨b, right_mem_Icc.2 h⟩ : ℝ) = e := by
  refine le_antisymm (φ ⟨b, right_mem_Icc.2 h⟩).2.2 ?_
  have := φ.monotone (show φ.symm ⟨e, right_mem_Icc.2 h'⟩ ≤ (⟨b, right_mem_Icc.2 h⟩ : Icc a b) from
    (φ.symm ⟨e, right_mem_Icc.2 h'⟩).2.2)
  rwa [φ.apply_symm_apply] at this

namespace Manifold

variable {k : ℕ} {s t s' t' : ℝ}

/-- The homeomorphism of cylinders over an increasing homeomorphism of intervals. -/
def cylinderMap (Y : Manifold k) (h : s < t) (h' : s' < t') (φ : Icc s t ≃o Icc s' t') :
    Y.cylinder h ≃ₜ Y.cylinder h' :=
  (Homeomorph.refl Y).prodCongr φ.toHomeomorph

/-- The homeomorphism of sides over an increasing homeomorphism of intervals. -/
def sideMap (Y : Manifold k) (h : s < t) (h' : s' < t') (φ : Icc s t ≃o Icc s' t') :
    Y.side h ≃ₜ Y.side h' :=
  (Homeomorph.refl ↥Y.rim).prodCongr φ.toHomeomorph

end Manifold

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields (n + 1))

/-- Homeomorphisms of cylinders keep their boundary values. -/
theorem map_cylinderField (Y : Manifold n) (d : S.BoundaryValue Y) {s t s' t' : ℝ} (h : s < t)
    (h' : s' < t') (φ : Icc s t ≃o Icc s' t') (a b : S.EndField Y d) :
    S.map (Manifold.boundaryMap (Y.cylinderMap h h' φ)) (S.cylinderField Y d h a b) =
      S.cylinderField Y d h' a b := by
  refine S.eq_cylinderField ?_
  have h₁ := Assembles.homeo (S := S)
    (Manifold.sumMap (Homeomorph.refl (Y.sum Y)) (Y.sideMap h' h φ.symm))
    (S.sumEquiv _ _ (S.sumEquiv Y Y (a.1, b.1), S.sideField Y n.le_succ d h'))
  rw [show S.map (Manifold.sumMap (Homeomorph.refl (Y.sum Y)) (Y.sideMap h' h φ.symm)) _ =
      S.sumEquiv _ _ (S.sumEquiv Y Y (a.1, b.1), S.sideField Y n.le_succ d h) from
    (S.map_sumEquiv _ _ _ _).trans (congrArg _ (Prod.ext (S.map_refl _ _)
      (S.map_sideField Y n.le_succ d h' h _ fun _ => rfl)))] at h₁
  refine ((h₁.comp (S.assembles_cylinderField Y d h a b)).comp_homeo
    (Manifold.boundaryMap (Y.cylinderMap h h' φ))).congr_map fun q => Subtype.ext ?_
  rcases q with (q | q) | q <;> refine Prod.ext rfl (Subtype.ext ?_)
  · exact orderIso_left h.le h'.le φ
  · exact orderIso_right h.le h'.le φ
  · exact congrArg Subtype.val (φ.apply_symm_apply q.2)

/-- The product field `a × [s, t]`. -/
def productField (Y : Manifold n) (a : S.Field Y) {s t : ℝ} (h : s < t) :
    S.Field (Y.cylinder h) :=
  S.map (Y.cylinderHomeo h) (S.prod Y n.lt_succ_self a)

theorem glueAlong_inj :
    ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W) {x y : S.Field X} {w : S.Field W},
      S.glueAlong h x = some w → S.glueAlong h y = some w → x = y
  | _, _, _, .homeo e, _, _, _, hx, hy =>
    (S.map e).injective ((Option.some.inj hx).trans (Option.some.inj hy).symm)
  | _, _, _, .glue g h, x, y, w, hx, hy => by
    obtain ⟨a, ha, haw⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨b, hb, hbw⟩ := Option.bind_eq_some_iff.1 hy
    obtain rfl := glueAlong_inj h haw hbw
    exact S.glue_injective g x y (Option.isSome_iff_exists.2 ⟨a, ha⟩) (ha.trans hb.symm)

/-- A regrouping of the pieces of a decomposition. -/
theorem glueAlong_regroup {k : ℕ} {P P' W : Manifold k} (π : P' ≃ₜ P) (h : GluingSequence P W)
    (x : S.Field P') :
    S.glueAlong ((GluingSequence.homeo π).append h) x = S.glueAlong h (S.map π x) := by
  rw [S.glueAlong_append]
  rfl

/-- Decompositions with the value of a product field on an end, read in the cylinder. -/
theorem exists_glueAlong_end {k : ℕ} (Y : Manifold k) (hk : k < n + 1) (a : S.Field Y)
    {s t : ℝ} (h : s < t) (x : Icc s t) (hx : (x : ℝ) = s ∨ (x : ℝ) = t) (R : Manifold k)
    (H : GluingSequence (Y.sum R) (Y.cylinder h).boundary)
    (hl : ∀ y, (H.proj (Sum.inl y)).1 = (y, x))
    (hr : Function.Injective fun r => H.proj (Sum.inr r)) :
    ∃ r, S.glueAlong H (S.sumEquiv Y R (a, r)) =
      some (S.bd (S.map (Y.cylinderHomeo h) (S.prod Y hk a))) := by
  let j := Manifold.boundaryMap (Y.cylinderHomeo h)
  let H' := H.append (.homeo j.symm)
  have hp : ∀ q, H'.proj q = j.symm (H.proj q) := fun q => GluingSequence.proj_append _ _ _
  obtain ⟨r, hr'⟩ := S.bd_prod_end Y hk a
    ⟨fun y => H'.proj (Sum.inl y), H'.proj.continuous.comp continuous_inl⟩ (iccHomeoI s t h x)
    (hx.imp
      (fun hs => Subtype.ext (by rw [iccHomeoI_apply_coe, hs]; simp))
      (fun ht => Subtype.ext (by
        rw [iccHomeoI_apply_coe, ht, div_self (sub_pos.2 h).ne']; rfl)))
    (fun y => (congrArg Subtype.val (hp _)).trans
      ((congrArg (Y.cylinderHomeo h).symm (hl y)).trans rfl)) R H' (fun _ => rfl)
    (fun q q' he => hr (j.symm.injective ((hp _).symm.trans (he.trans (hp _)))))
  refine ⟨r, ?_⟩
  replace hr' := (S.glueAlong_append H (.homeo j.symm) _).symm.trans hr'
  obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.1 hr'
  rw [hw, S.bd_map, ← (Option.some.inj hw'), S.map_symm]

/-- The two boundary values on the corners of a cylinder are the one on each side. -/
theorem bd_ends_of_glue {k : ℕ} {Y : Manifold (k + 1)} (hk : k + 1 ≤ n + 1)
    {d : S.BoundaryValue Y} {s t : ℝ} {h : s < t} {b b' : S.Field Y}
    {w : S.Field (Y.cylinder h).boundary}
    (hw : S.glue (Y.cylinderCorners h)
      (S.sumEquiv _ _ (S.sumEquiv Y Y (b, b'), S.sideField Y hk d h)) = some w) :
    S.bd b = d ∧ S.bd b' = d := by
  let B := Y.boundary
  let j : (B.sum B).sum (B.sum B) ≃ₜ ((Y.sum Y).sum (Y.side h)).boundary :=
    ((Manifold.boundarySum Y Y).sumCongr (B.endsHomeo h (Manifold.rim_boundary Y)) :
      (B.sum B).sum (B.sum B) ≃ₜ (Y.sum Y).boundary.sum (Y.side h).boundary).trans
        (Manifold.boundarySum (Y.sum Y) (Y.side h))
  obtain ⟨r⟩ := S.nonempty_unique_field (Manifold.none k) (by omega) inferInstance
  obtain ⟨δ, r', hδ⟩ := S.exists_split_of_isSome_glue (Y.cylinderCorners h) (Manifold.none k)
    (.homeo ((Manifold.sumNone _).trans j))
    (fun q => Subtype.ext (by rcases q with (q | q) | (q | q) <;> rfl))
    (fun q => q.elim) _ (Option.isSome_iff_exists.2 ⟨w, hw⟩)
  obtain ⟨⟨δ₀, δ₁⟩, rfl⟩ := (S.sumEquiv B B).surjective δ
  obtain rfl : r' = r.default := r.uniq _
  replace hδ := (S.map_trans _ _ _).symm.trans (Option.some.inj hδ)
  rw [show S.map (Manifold.sumNone _) _ = _ from S.map_sumNone _ _ _ r.uniq] at hδ
  have hbd : S.bd (S.sumEquiv _ _ (S.sumEquiv Y Y (b, b'), S.sideField Y hk d h)) =
      S.map j (S.sumEquiv _ _
        (S.sumEquiv B B (S.bd b, S.bd b'), S.sumEquiv B B (d, d))) := by
    rw [S.bd_sumEquiv, S.bd_sumEquiv, show S.bd (S.sideField Y hk d h) =
      S.map (B.endsHomeo h (Manifold.rim_boundary Y)) (S.sumEquiv B B (d, d)) from
        S.bd_map_prod B hk (Manifold.rim_boundary Y) d h]
    refine Eq.symm ((S.map_trans _ _ _).trans (congrArg _ ?_))
    exact S.map_sumEquiv (Manifold.boundarySum Y Y) (B.endsHomeo h (Manifold.rim_boundary Y)) _ _
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1
    ((S.sumEquiv _ _).injective ((S.map j).injective (hδ.trans hbd)))
  obtain ⟨h₁, h₁'⟩ := Prod.ext_iff.1 ((S.sumEquiv B B).injective h₁)
  obtain ⟨h₂, h₂'⟩ := Prod.ext_iff.1 ((S.sumEquiv B B).injective h₂)
  exact ⟨h₁.symm.trans h₂, h₁'.symm.trans h₂'⟩

/-- Fields on the two ends and the side glue in two steps, through the cap. -/
theorem exists_glue_cap {k : ℕ} {Y : Manifold (k + 1)} (hk : k + 1 ≤ n + 1)
    {d : S.BoundaryValue Y} {s t : ℝ} (h : s < t) {b b' : S.Field Y} (hb : S.bd b = d)
    (hb' : S.bd b' = d) : ∃ r w, S.glue (Y.capGlue h) (S.sumEquiv _ _ (b, r)) = some w ∧
      S.Assembles (Y.cylinderParts h)
        (S.sumEquiv _ _ (S.sumEquiv Y Y (b, b'), S.sideField Y hk d h)) w := by
  let B := Y.boundary
  let e := B.endsHomeo h (Manifold.rim_boundary Y)
  let j : (B.sum B).sum B ≃ₜ (Y.sum (Y.side h)).boundary :=
    (((Manifold.assoc B B B).trans
      ((Homeomorph.refl B).sumCongr ((Manifold.swap B B).trans e) :
        B.sum (B.sum B) ≃ₜ Y.boundary.sum (Y.side h).boundary)).trans
          (Manifold.boundarySum Y (Y.side h)))
  have hj : S.map j (S.sumEquiv _ _ (S.sumEquiv B B (d, d), d)) =
      S.bd (S.sumEquiv _ _ (b', S.sideField Y hk d h)) := by
    rw [S.bd_sumEquiv, show S.bd (S.sideField Y hk d h) = S.map e (S.sumEquiv B B (d, d)) from
      S.bd_map_prod B hk (Manifold.rim_boundary Y) d h, hb']
    refine (S.map_trans _ _ _).trans (congrArg _ ?_)
    refine (S.map_trans _ _ _).trans ((congrArg _ (S.map_sumAssoc B B B d d d)).trans ?_)
    refine (S.map_sumEquiv (Y' := (Y.side h).boundary) (Homeomorph.refl B)
      ((Manifold.swap B B).trans e) d (S.sumEquiv B B (d, d))).trans ?_
    exact congrArg (S.sumEquiv _ _) (Prod.ext (S.map_refl _ d)
      ((S.map_trans _ _ _).trans (congrArg _ (S.map_sumComm B B d d))))
  have hs : ∀ q, j (Sum.inl q) = (Y.capParts h).seams q := fun q =>
    Subtype.ext (by rcases q with q | q <;> rfl)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1
    (S.isSome_glue (Y.capParts h) B (.homeo j) hs _ d d (congrArg some hj))
  have hbd : S.map (Y.capBottomHomeo h) d = S.bd r := Option.some.inj
    (S.bd_glue (Y.capParts h) B (.homeo j) (.homeo (Y.capBottomHomeo h)) hs (fun _ => rfl)
      _ r d d (congrArg some hj) hr)
  let J : B.sum B ≃ₜ (Y.sum (Y.cap h)).boundary :=
    ((Homeomorph.refl B).sumCongr (Y.capBottomHomeo h) :
      B.sum B ≃ₜ Y.boundary.sum (Y.cap h).boundary).trans (Manifold.boundarySum Y (Y.cap h))
  obtain ⟨w, hw, hA⟩ := S.exists_glue_of_seams (Y.capGlue h) (by omega) J
    (fun q => Subtype.ext (by rcases q with q | q <;> rfl)) (x := S.sumEquiv _ _ (b, r)) d (by
      rw [S.bd_sumEquiv, hb, ← hbd]
      refine Eq.symm ((S.map_trans _ _ _).trans (congrArg _ ?_))
      exact (S.map_sumEquiv (Y' := (Y.cap h).boundary) (Homeomorph.refl B) (Y.capBottomHomeo h)
        d d).trans (congrArg (S.sumEquiv _ _) (Prod.ext (S.map_refl _ d) rfl)))
  refine ⟨r, w, hw, ?_⟩
  have hid := Assembles.homeo (S := S) (Homeomorph.refl Y) b
  rw [S.map_refl] at hid
  have hcap : S.Assembles (Y.capParts h).proj (S.sumEquiv _ _ (b', S.sideField Y hk d h)) r :=
    ⟨.glue (Y.capParts h) (.homeo (Homeomorph.refl _)), fun _ => rfl,
      Option.bind_eq_some_iff.2 ⟨r, hr, congrArg some (S.map_refl _ r)⟩⟩
  have h₀ := Assembles.homeo (S := S) (Manifold.assoc Y Y (Y.side h))
    (S.sumEquiv _ _ (S.sumEquiv Y Y (b, b'), S.sideField Y hk d h))
  rw [show S.map (Manifold.assoc Y Y (Y.side h)) _ = _ from S.map_sumAssoc Y Y _ b b' _] at h₀
  refine ((h₀.comp (hid.sum hcap)).comp hA).congr_map fun q => ?_
  rcases q with (q | q) | q <;> rfl

/-- The end field of a decomposition of the boundary of a product field is its field. -/
theorem eq_of_assembles_bottom {k : ℕ} {Y : Manifold (k + 1)} (hk : k + 1 ≤ n + 1)
    (hk' : k + 1 < n + 1) {d : S.BoundaryValue Y} {a c c' : S.Field Y} {s t : ℝ} (h : s < t)
    (hc : S.bd c = d) (hc' : S.bd c' = d)
    (hA : S.Assembles (Y.cylinderParts h)
      (S.sumEquiv _ _ (S.sumEquiv Y Y (c, c'), S.sideField Y hk d h))
      (S.bd (S.map (Y.cylinderHomeo h) (S.prod Y hk' a)))) : a = c := by
  obtain ⟨r, w, hw, hwA⟩ := S.exists_glue_cap hk h hc hc'
  obtain rfl := hwA.unique hA
  obtain ⟨r', hr'⟩ := S.exists_glueAlong_end Y hk' a h ⟨s, left_mem_Icc.2 h.le⟩ (Or.inl rfl)
    (Y.cap h) (.glue (Y.capGlue h) (.homeo (Homeomorph.refl _))) (fun _ => rfl)
    (fun _ _ he => Subtype.ext he)
  obtain ⟨w', hw', he⟩ := Option.bind_eq_some_iff.1 hr'
  obtain rfl : w' = S.bd (S.map (Y.cylinderHomeo h) (S.prod Y hk' a)) :=
    (S.map_refl _ w').symm.trans (Option.some.inj he)
  exact ((Prod.ext_iff.1 ((S.sumEquiv _ _).injective (S.glue_injective (Y.capGlue h) _ _
    (Option.isSome_iff_exists.2 ⟨_, hw⟩) (hw.trans hw'.symm)))).1).symm

/-- A product field is assembled from its value on the two ends and the product on the side. -/
theorem assembles_bd_prod : ∀ {k : ℕ} (Y : Manifold k) (hk : k ≤ n + 1) (hk' : k < n + 1)
    (d : S.BoundaryValue Y) (a : S.Field Y) {s t : ℝ} (h : s < t), S.HasBoundary a d →
      S.Assembles (Y.cylinderParts h)
        (S.sumEquiv _ _ (S.sumEquiv Y Y (a, a), S.sideField Y hk d h))
        (S.bd (S.map (Y.cylinderHomeo h) (S.prod Y hk' a))) := by
  intro k Y hk hk' d a s t h ha
  rcases k with _ | m
  · let P := Manifold.homeoOfBijective _ (Y.continuous_cylinderParts h)
      (Y.cylinderParts_bijective_zero h)
    obtain ⟨q, hq⟩ := (S.map P).surjective (S.bd (S.map (Y.cylinderHomeo h) (S.prod Y hk' a)))
    obtain ⟨⟨c, σ⟩, rfl⟩ := (S.sumEquiv _ _).surjective q
    obtain ⟨⟨b, b'⟩, rfl⟩ := (S.sumEquiv Y Y).surjective c
    obtain ⟨u⟩ := S.nonempty_unique_field (Y.side h) hk
      (inferInstanceAs (IsEmpty (↥Y.rim × _)))
    obtain rfl : σ = S.sideField Y hk d h := (u.uniq _).trans (u.uniq _).symm
    let π₀ : Y.sum (Y.sum (Y.side h)) ≃ₜ (Y.sum Y).sum (Y.side h) := (Manifold.assoc Y Y _).symm
    let π₁ : Y.sum (Y.sum (Y.side h)) ≃ₜ (Y.sum Y).sum (Y.side h) :=
      π₀.trans (Manifold.sumMap (Manifold.swap Y Y) (Homeomorph.refl _))
    obtain ⟨r₀, hr₀⟩ := S.exists_glueAlong_end Y hk' a h _ (Or.inl rfl) _ (.homeo (π₀.trans P))
      (fun _ => rfl) ((π₀.trans P).injective.comp Sum.inr_injective)
    obtain ⟨r₁, hr₁⟩ := S.exists_glueAlong_end Y hk' a h _ (Or.inr rfl) _ (.homeo (π₁.trans P))
      (fun _ => rfl) ((π₁.trans P).injective.comp Sum.inr_injective)
    obtain ⟨⟨c₀, σ₀⟩, rfl⟩ := (S.sumEquiv Y (Y.side h)).surjective r₀
    obtain ⟨⟨c₁, σ₁⟩, rfl⟩ := (S.sumEquiv Y (Y.side h)).surjective r₁
    have e₀ := (S.map P).injective
      (((S.map_trans π₀ P _).symm.trans (Option.some.inj hr₀)).trans hq.symm)
    rw [show S.map π₀ _ = _ from S.map_sumAssoc_symm _ _ _ a c₀ σ₀] at e₀
    have e₁ := (S.map P).injective
      (((S.map_trans π₁ P _).symm.trans (Option.some.inj hr₁)).trans hq.symm)
    rw [show S.map π₁ _ = S.sumEquiv _ _ (S.sumEquiv Y Y (c₁, a), σ₁) from (S.map_trans _ _ _).trans
      ((congrArg _ (S.map_sumAssoc_symm _ _ _ a c₁ σ₁)).trans ((S.map_sumEquiv _ _ _ _).trans
        (congrArg _ (Prod.ext (S.map_sumComm Y Y a c₁) (S.map_refl _ σ₁)))))] at e₁
    have hb := Prod.ext_iff.1 ((S.sumEquiv Y Y).injective
      (Prod.ext_iff.1 ((S.sumEquiv _ _).injective e₀)).1)
    have hb' := Prod.ext_iff.1 ((S.sumEquiv Y Y).injective
      (Prod.ext_iff.1 ((S.sumEquiv _ _).injective e₁)).1)
    exact ⟨.homeo P, fun _ => rfl, congrArg some ((congrArg (fun c => S.map P
      (S.sumEquiv _ _ (S.sumEquiv Y Y c, S.sideField Y hk d h)))
        (Prod.ext (x := (a, a)) (y := (b, b')) hb.1 hb'.2)).trans hq)⟩
  · let E := S.bd (S.map (Y.cylinderHomeo h) (S.prod Y hk' a))
    let j := Manifold.boundaryMap (Y.cylinderHomeo h)
    let π : Y.boundary.prodInterval.sum (Y.sum Y) ≃ₜ (Y.sum Y).sum (Y.side h) :=
      (Manifold.sumMap (Y.boundary.cylinderHomeo h : _ ≃ₜ Y.side h) (Homeomorph.refl _)).trans
        (Manifold.swap _ _)
    let H := (GluingSequence.homeo π).append (.glue (Y.cylinderCorners h) (.homeo j.symm))
    have hp : ∀ q, (H.proj q).1 = (Y.cylinderHomeo h).symm (Y.cylinderParts h (π q)).1 :=
      fun q => by
        rw [show H.proj q = _ from GluingSequence.proj_append _ _ q]
        rfl
    obtain ⟨r, hr⟩ := S.bd_prod_side Y hk' (Nat.lt_of_succ_lt hk') a
      ⟨fun q => H.proj (Sum.inl q), H.proj.continuous.comp continuous_inl⟩
      (fun q => (hp _).trans (Prod.ext rfl ((iccHomeoI s t h).apply_symm_apply q.2))) _ H
      (fun _ => rfl) (fun q q' he => (Y.cylinderParts_inl_injective h) (Subtype.ext
        ((Y.cylinderHomeo h).symm.injective
          ((hp _).symm.trans ((congrArg Subtype.val he).trans (hp _))))))
    obtain ⟨⟨b, b'⟩, rfl⟩ := (S.sumEquiv Y Y).surjective r
    obtain rfl : S.bd a = d := ha
    replace hr := (S.glueAlong_regroup π _ _).symm.trans hr
    rw [show S.map π _ = S.sumEquiv _ _ (S.sumEquiv Y Y (b, b'), S.sideField Y hk (S.bd a) h) from
      (S.map_trans _ _ _).trans ((congrArg _ (S.map_sumEquiv _ _ _ _)).trans
        ((S.map_sumComm _ _ _ _).trans
          (congrArg _ (Prod.ext (S.map_refl _ _) rfl))))] at hr
    obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.1 hr
    obtain rfl : w = E := by
      show w = S.bd _
      rw [S.bd_map, ← Option.some.inj hw', S.map_symm]
    have A : S.Assembles (Y.cylinderParts h)
        (S.sumEquiv _ _ (S.sumEquiv Y Y (b, b'), S.sideField Y hk (S.bd a) h)) E :=
      ⟨.glue (Y.cylinderCorners h) (.homeo (Homeomorph.refl _)), fun _ => rfl,
        Option.bind_eq_some_iff.2 ⟨_, hw, congrArg some (S.map_refl _ _)⟩⟩
    obtain ⟨hb, hb'⟩ := S.bd_ends_of_glue hk hw
    have h' : 1 - t < 1 - s := sub_lt_sub_left h 1
    let fl := Y.cylinderFlip h h' rfl rfl
    have hE : S.map (Manifold.boundaryMap fl) E =
        S.bd (S.map (Y.cylinderHomeo h') (S.prod Y hk' a)) :=
      (S.bd_map fl _).symm.trans (congrArg _ ((S.map_trans _ _ _).symm.trans
        (S.map_cylinder_prod Y hk' a h' ((Y.cylinderHomeo h).trans fl) fun _ => rfl)))
    have hA' := S.assembles_cylinderFlip Y hk (S.bd a) h h' rfl rfl A
    rw [hE] at hA'
    obtain rfl := S.eq_of_assembles_bottom hk hk' h hb hb' A
    obtain rfl := S.eq_of_assembles_bottom hk hk' h' hb' hb hA'
    exact A

/-- The boundary value of a product field. -/
theorem bd_productField (Y : Manifold n) (d : S.BoundaryValue Y) (a : S.EndField Y d) {s t : ℝ}
    (h : s < t) : S.bd (S.productField Y a.1 h) = S.cylinderField Y d h a a :=
  S.eq_cylinderField (S.assembles_bd_prod Y n.le_succ n.lt_succ_self d a.1 h a.2)

/-- Homeomorphisms of cylinders keep product fields. -/
theorem map_productField (Y : Manifold n) (a : S.Field Y) {s t s' t' : ℝ} (h : s < t)
    (h' : s' < t') (φ : Icc s t ≃o Icc s' t') :
    S.map (Y.cylinderMap h h' φ) (S.productField Y a h) = S.productField Y a h' :=
  (S.map_trans _ _ _).symm.trans (S.map_cylinder_prod Y n.lt_succ_self a h'
    ((Y.cylinderHomeo h).trans (Y.cylinderMap h h' φ)) fun _ => rfl)

end SystemOfFields

end BlobComplex

end
