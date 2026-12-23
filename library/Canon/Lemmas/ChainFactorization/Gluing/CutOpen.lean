/-
Boundary values of cylinders and marked pieces as cut-open boundary values.
-/
import Canon.BlobComplex.Action
import Canon.BlobComplex.BoundaryFields

/-!
# Cut-open boundary values of cylinders and marked pieces

The boundary values of adjacent cylinders with a common value on the common end are cut open from
that of their union, and likewise for a marked piece of a collared gluing and a cylinder next to
it.  Compatibility is kept when a gluing is precomposed with a homeomorphism.

## Main results

* `BlobComplex.SystemOfFields.GluesTo.precomp`: compatibility for `g.precomp e`.
* `BlobComplex.SystemOfFields.gluesTo_cylinders`, `gluesTo_lower`, `gluesTo_upper`.
-/

noncomputable section

namespace BlobComplex.SystemOfFields

/-- Cut-open boundary values, moved by a homeomorphism of the manifold that is glued. -/
theorem GluesTo.precomp {N k : ℕ} {S : SystemOfFields N} {X X' W : Manifold (k + 1)}
    {g : Gluing X W} {c' : S.Field X.boundary} {c : S.Field W.boundary} (hg : S.GluesTo g c' c)
    (e : X' ≃ₜ X) (c'' : S.Field X'.boundary) (hc : S.map (Manifold.boundaryMap e) c'' = c') :
    S.GluesTo (g.precomp e) c'' c := by
  obtain ⟨R, h, h', hh, hh', a, r, hc', hcW⟩ := hg
  refine ⟨R, h.append (.homeo (Manifold.boundaryMap e).symm), h', fun p => ?_, fun x => ?_, a, r,
    ?_, hcW⟩
  · refine (GluingSequence.proj_append _ _ _).trans
      ((congrArg (GluingSequence.homeo (Manifold.boundaryMap e).symm).proj (hh p)).trans ?_)
    rcases p with p | p <;> rfl
  · exact (hh' x).trans (congrArg g.proj ((congrArg (fun q : X'.boundary => e q.1)
      (GluingSequence.proj_append _ _ _)).trans (e.apply_symm_apply _)).symm)
  · exact (S.glueAlong_append _ _ _).trans ((congrArg (fun o => Option.bind o _) hc').trans
      (congrArg some ((congrArg (S.map _) hc.symm).trans (S.map_symm' _ _))))

variable {n : ℕ} (S : SystemOfFields (n + 1))

/-- Adjacent cylinders with a common value on the common end. -/
theorem gluesTo_cylinders (Y : Manifold n) (d : S.BoundaryValue Y) {r s t : ℝ} (h : r < s)
    (h' : s < t) (a b c : S.EndField Y d) :
    S.GluesTo (Y.cylinderGlue h h')
      (S.map (Manifold.boundarySum _ _) (S.sumEquiv _ _
        (S.cylinderField Y d h a b, S.cylinderField Y d h' b c)))
      (S.cylinderField Y d (h.trans h') a c) :=
  S.exists_cutOpen_of_parts (Y.cylinderGlue h h')
    (S.assembles_cylinderField Y d h a b) (S.assembles_cylinderField Y d h' b c)
    (S.assembles_cylinderField Y d (h.trans h') a c) (S.assembles_side Y n.le_succ d h h')
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

variable {M M' : Manifold (n + 1)} {Y : Manifold n} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y}

/-- A marked piece and the cylinder above it. -/
theorem gluesTo_lower (X : CollaredGluing p p') {d : S.BoundaryValue Y} {c : S.Field p.rest}
    (hc : p.Restricts d c) {r s : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1)
    (a b : S.EndField Y d) :
    S.GluesTo (X.lowerGlue hr h hs)
      (S.map (Manifold.boundarySum _ _) (S.sumEquiv _ _
        (S.lowerField X hc hr (h.trans hs) a, S.cylinderField Y d h a b)))
      (S.lowerField X hc (hr.trans h) hs b) :=
  S.exists_cutOpen_of_parts (X.lowerGlue hr h hs)
    (S.assembles_lowerField X hc hr (h.trans hs) a) (S.assembles_cylinderField Y d h a b)
    (S.assembles_lowerField X hc (hr.trans h) hs b) (S.assembles_side Y n.le_succ d hr h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- A cylinder and the marked piece above it. -/
theorem gluesTo_upper (X : CollaredGluing p p') {d : S.BoundaryValue Y} {c : S.Field p'.rest}
    (hc : p'.Restricts d c) {r s : ℝ} (hr : 0 < r) (h : r < s) (hs : s < 1)
    (a b : S.EndField Y d) :
    S.GluesTo (X.upperGlue hr h hs)
      (S.map (Manifold.boundarySum _ _) (S.sumEquiv _ _
        (S.cylinderField Y d h a b,
          S.lowerField X.symm hc (sub_pos.2 hs) (sub_lt_self 1 (hr.trans h)) b)))
      (S.lowerField X.symm hc (sub_pos.2 (h.trans hs)) (sub_lt_self 1 hr) a) := by
  refine (S.gluesTo_lower X.symm hc (sub_pos.2 hs) (sub_lt_sub_left h 1) (sub_lt_self 1 hr) b a
    ).precomp _ _ ?_
  let fl := Y.cylinderFlip h (sub_lt_sub_left h 1) rfl rfl
  have hfl : S.map (Manifold.boundaryMap fl) (S.cylinderField Y d h a b) =
      S.cylinderField Y d (sub_lt_sub_left h 1) b a :=
    S.eq_cylinderField (S.assembles_cylinderFlip Y n.le_succ d h _ rfl rfl
      (S.assembles_cylinderField Y d h a b))
  let Q := X.symm.lower (sub_pos.2 hs) (sub_lt_self 1 (hr.trans h))
  let e := (Manifold.sumMap fl (Homeomorph.refl Q)).trans (Manifold.swap _ _)
  show S.map (Manifold.boundaryMap e) _ = _
  let e' := (Manifold.sumMap (Manifold.boundaryMap fl) (Homeomorph.refl Q.boundary)).trans
    (Manifold.swap _ _)
  have he : (Manifold.boundarySum _ Q).trans (Manifold.boundaryMap e) =
      e'.trans (Manifold.boundarySum Q _) := Homeomorph.ext fun q => by
    rcases q with q | q <;> rfl
  refine (S.map_trans _ _ _).symm.trans ?_
  rw [he]
  refine (S.map_trans _ _ _).trans (congrArg _ ?_)
  refine (S.map_trans _ _ _).trans ((congrArg _ ((S.map_sumEquiv _ _ _ _).trans
    (congrArg _ (Prod.ext (y := (S.cylinderField Y d (sub_lt_sub_left h 1) b a,
      S.lowerField X.symm hc (sub_pos.2 hs) (sub_lt_self 1 (hr.trans h)) b)) hfl
        (S.map_refl _ _))))).trans ?_)
  exact S.map_sumComm _ _ _ _

end BlobComplex.SystemOfFields

end
