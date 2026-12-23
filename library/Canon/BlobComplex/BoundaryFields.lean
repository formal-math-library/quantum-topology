/-
Boundary values of labelled cylinders and of marked pieces of a collared gluing.
-/
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.ChainFactorization.Gluing.PartsGluing

/-!
# Boundary values on cylinders and marked pieces

A field `d` on `∂Y` and fields on `Y` that restrict to it give boundary values of the cylinders
`Y × [s, t]` and of the parts of a collared gluing below and above a level.  Fields with these
boundary values glue along common ends.

## Main definitions

* `BlobComplex.SystemOfFields.cylinderField`: the boundary value of a labelled cylinder.
* `BlobComplex.SystemOfFields.lowerField`: the boundary value of a marked piece.
* `BlobComplex.CollaredGluing.upperGlue`: the gluing of a cylinder to the part above it.
* `BlobComplex.BoundaryPart.Splits`: a boundary value splittable along `∂Y`.
-/

open Set

noncomputable section

namespace BlobComplex

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields (n + 1))

/-- The fields on `Y` that restrict to `d` on the boundary. -/
abbrev EndField (Y : Manifold n) (d : S.BoundaryValue Y) : Type :=
  {a : S.Field Y // S.HasBoundary a d}

/-- The **boundary value of a labelled cylinder**: the field on `∂(Y × [s, t])` that is `a` and
`b` on the two ends and the product field `d × [s, t]` on the side.

See more: morrison-walker-blob-complex p.67
See more: morrison-walker-blob-complex p.98
See more: morrison-walker-blob-complex p.16
Convention: `Y` may have boundary, a generalisation: then the side carries the product field of `d` with the closed interval from `s` to `t`, like the collar in a collar map; for closed `Y` only the ends remain. The glued field is unique, by associativity of gluing. -/
def cylinderField (Y : Manifold n) (d : S.BoundaryValue Y) {s t : ℝ} (h : s < t)
    (a b : S.EndField Y d) : S.Field (Y.cylinder h).boundary :=
  Classical.choose (p := fun e => S.Assembles (Y.cylinderParts h)
      (S.sumEquiv _ _ (S.sumEquiv Y Y (a.1, b.1), S.sideField Y n.le_succ d h)) e)
    (S.exists_cylinderBoundary Y n.le_succ d a.1 b.1 a.2 b.2 h)

theorem assembles_cylinderField (Y : Manifold n) (d : S.BoundaryValue Y) {s t : ℝ} (h : s < t)
    (a b : S.EndField Y d) : S.Assembles (Y.cylinderParts h)
      (S.sumEquiv _ _ (S.sumEquiv Y Y (a.1, b.1), S.sideField Y n.le_succ d h))
      (S.cylinderField Y d h a b) :=
  (S.exists_cylinderBoundary Y n.le_succ d a.1 b.1 a.2 b.2 h).choose_spec

/-- Any field assembled from the same parts is the boundary value of the cylinder. -/
theorem eq_cylinderField {Y : Manifold n} {d : S.BoundaryValue Y} {s t : ℝ} {h : s < t}
    {a b : S.EndField Y d} {e : S.Field (Y.cylinder h).boundary}
    (H : S.Assembles (Y.cylinderParts h)
      (S.sumEquiv _ _ (S.sumEquiv Y Y (a.1, b.1), S.sideField Y n.le_succ d h)) e) :
    e = S.cylinderField Y d h a b :=
  H.unique (S.assembles_cylinderField Y d h a b)

variable {M M' : Manifold (n + 1)} {Y : Manifold n} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y}

/-- The **boundary value of a marked piece**: the field on `∂(M ∪ (Y × [0, t]))` that is `c` on
the rest of `∂M`, `a` at the level `t` and the product field `d × [0, t]` on the side.

See more: morrison-walker-blob-complex p.80
See more: morrison-walker-blob-complex p.98
See more: morrison-walker-blob-complex p.16
Convention: `Y` may have boundary, a generalisation: then the side carries the product field of `d` with the closed interval from `0` to `t`, like the collar in a collar map. The glued field is unique, by associativity of gluing. -/
def lowerField (X : CollaredGluing p p') {d : S.BoundaryValue Y} {c : S.Field p.rest}
    (hc : p.Restricts d c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (a : S.EndField Y d) :
    S.Field (X.lower h0 h1).boundary :=
  Classical.choose (p := fun e => S.Assembles (X.lowerParts h0 h1)
      (S.sumEquiv _ _ (S.sumEquiv p.rest Y (c, a.1), S.sideField Y n.le_succ d h0)) e)
    (S.exists_lowerBoundary X n.le_succ d c a.1 hc a.2 h0 h1)

theorem assembles_lowerField (X : CollaredGluing p p') {d : S.BoundaryValue Y}
    {c : S.Field p.rest} (hc : p.Restricts d c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (a : S.EndField Y d) : S.Assembles (X.lowerParts h0 h1)
      (S.sumEquiv _ _ (S.sumEquiv p.rest Y (c, a.1), S.sideField Y n.le_succ d h0))
      (S.lowerField X hc h0 h1 a) :=
  (S.exists_lowerBoundary X n.le_succ d c a.1 hc a.2 h0 h1).choose_spec

/-- Fields on adjacent cylinders with a common value on the common end glue. -/
theorem exists_glue_cylinders (Y : Manifold n) (d : S.BoundaryValue Y) {r s t : ℝ} (h : r < s)
    (h' : s < t) (a b c : S.EndField Y d) (x : S.Field (Y.cylinder h))
    (z : S.Field (Y.cylinder h')) (hx : S.bd x = S.cylinderField Y d h a b)
    (hz : S.bd z = S.cylinderField Y d h' b c) :
    ∃ w, S.glueAlong (.glue (Y.cylinderGlue h h') (.homeo (Homeomorph.refl _)))
        (S.sumEquiv _ _ (x, z)) = some w ∧
      S.bd w = S.cylinderField Y d (h.trans h') a c := by
  obtain ⟨w, hw, hw'⟩ := S.exists_glue_of_parts (Y.cylinderGlue h h')
    (S.assembles_cylinderField Y d h a b) (S.assembles_cylinderField Y d h' b c)
    (S.assembles_cylinderField Y d (h.trans h') a c) (S.assembles_side Y n.le_succ d h h')
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hx hz
  exact ⟨w, Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl _ w)⟩, hw'⟩

/-- A field on the lower part and one on the cylinder above it glue. -/
theorem exists_glue_lower (X : CollaredGluing p p') {d : S.BoundaryValue Y} {c : S.Field p.rest}
    (hc : p.Restricts d c) {r s : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1) (a b : S.EndField Y d)
    (x : S.Field (X.lower hr (h.trans hs))) (z : S.Field (Y.cylinder h))
    (hx : S.bd x = S.lowerField X hc hr (h.trans hs) a)
    (hz : S.bd z = S.cylinderField Y d h a b) :
    ∃ w, S.glueAlong (.glue (X.lowerGlue hr h hs) (.homeo (Homeomorph.refl _)))
        (S.sumEquiv _ _ (x, z)) = some w ∧
      S.bd w = S.lowerField X hc (hr.trans h) hs b := by
  obtain ⟨w, hw, hw'⟩ := S.exists_glue_of_parts (X.lowerGlue hr h hs)
    (S.assembles_lowerField X hc hr (h.trans hs) a) (S.assembles_cylinderField Y d h a b)
    (S.assembles_lowerField X hc (hr.trans h) hs b) (S.assembles_side Y n.le_succ d hr h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hx hz
  exact ⟨w, Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl _ w)⟩, hw'⟩

end SystemOfFields

namespace CollaredGluing

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y}

/-- The gluing of a cylinder to the part above it. -/
def upperGlue (X : CollaredGluing p p') {r s : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1) :
    Gluing ((Y.cylinder h).sum (X.symm.lower (sub_pos.2 hs) (sub_lt_self 1 (hr.trans h))))
      (X.symm.lower (sub_pos.2 (h.trans hs)) (sub_lt_self 1 hr)) :=
  (X.symm.lowerGlue (sub_pos.2 hs) (sub_lt_sub_left h 1) (sub_lt_self 1 hr)).precomp
    ((Manifold.sumMap (Y.cylinderFlip h (sub_lt_sub_left h 1) rfl rfl)
      (Homeomorph.refl _)).trans (Manifold.swap _ _))

end CollaredGluing

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields (n + 1)) {M M' : Manifold (n + 1)} {Y : Manifold n}
  {p : BoundaryPart M Y} {p' : BoundaryPart M' Y}

/-- A field on a cylinder and one on the part above it glue. -/
theorem exists_glue_upper (X : CollaredGluing p p') {d : S.BoundaryValue Y}
    {c : S.Field p'.rest} (hc : p'.Restricts d c) {r s : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1)
    (a b : S.EndField Y d) (x : S.Field (Y.cylinder h))
    (z : S.Field (X.symm.lower (sub_pos.2 hs) (sub_lt_self 1 (hr.trans h))))
    (hx : S.bd x = S.cylinderField Y d h a b)
    (hz : S.bd z = S.lowerField X.symm hc (sub_pos.2 hs) (sub_lt_self 1 (hr.trans h)) b) :
    ∃ w, S.glueAlong (.glue (X.upperGlue hr h hs) (.homeo (Homeomorph.refl _)))
        (S.sumEquiv _ _ (x, z)) = some w ∧
      S.bd w = S.lowerField X.symm hc (sub_pos.2 (h.trans hs)) (sub_lt_self 1 hr) a := by
  let h' : (1 : ℝ) - s < 1 - r := sub_lt_sub_left h 1
  let fl := Y.cylinderFlip h h' rfl rfl
  obtain ⟨w, hw, hw'⟩ := S.exists_glue_lower X.symm hc (sub_pos.2 hs) h' (sub_lt_self 1 hr) b a z
    (S.map fl x) hz (by
      rw [S.bd_map, hx]
      exact S.eq_cylinderField
        (S.assembles_cylinderFlip Y n.le_succ d h h' rfl rfl (S.assembles_cylinderField Y d h a b)))
  refine ⟨w, ?_, hw'⟩
  let e := (Manifold.sumMap fl (Homeomorph.refl (X.symm.lower (sub_pos.2 hs)
    (sub_lt_self 1 (hr.trans h))))).trans (Manifold.swap _ _)
  have he : S.map e (S.sumEquiv _ _ (x, z)) = S.sumEquiv _ _ (z, S.map fl x) :=
    (S.map_trans _ _ _).trans ((congrArg _ ((S.map_sumEquiv fl (Homeomorph.refl _) x z).trans
      (congrArg _ (Prod.ext (y := (S.map fl x, z)) rfl (S.map_refl _ z))))).trans
        (S.map_sumComm _ _ _ _))
  have hg := S.glue_map (X.upperGlue hr h hs)
    (X.symm.lowerGlue (sub_pos.2 hs) h' (sub_lt_self 1 hr)) e (Homeomorph.refl _) (fun _ => rfl)
    (S.sumEquiv _ _ (x, z))
  rw [he] at hg
  obtain ⟨w₁, hw₁, hw₂⟩ := Option.bind_eq_some_iff.1 hw
  obtain rfl : w₁ = w := (S.map_refl _ w₁).symm.trans (Option.some.inj hw₂)
  obtain ⟨w₀, hw₀, hw₀'⟩ := Option.map_eq_some_iff.1 (hg.symm.trans hw₁)
  exact Option.bind_eq_some_iff.2 ⟨w₀, hw₀, congrArg some hw₀'⟩

end SystemOfFields

/-- The boundary value `c` of `M ∪_Y M'` is **splittable along `∂Y`**, with `cM` and `cM'` on
the two rests: the boundary is glued from the rests, and `cM` and `cM'` glue to `c`.

See more: morrison-walker-blob-complex p.15
Convention: fields on the boundary are split by gluing decompositions, as in the source's gluing with corners. -/
def BoundaryPart.Splits {n : ℕ} {S : SystemOfFields (n + 1)} {M M' : Manifold (n + 1)}
    {Y : Manifold n} {p : BoundaryPart M Y} {p' : BoundaryPart M' Y} (W : p.GluedAlong p')
    (c : S.Field W.total.boundary) (cM : S.Field p.rest) (cM' : S.Field p'.rest) : Prop :=
  ∃ h : GluingSequence (p.rest.sum p'.rest) W.total.boundary,
    (∀ r, (h.proj r).1 =
      W.gluing.proj (Sum.map (fun a => (p.restIncl a).1) (fun a => (p'.restIncl a).1) r)) ∧
    S.glueAlong h (S.sumEquiv _ _ (cM, cM')) = some c

end BlobComplex

end
