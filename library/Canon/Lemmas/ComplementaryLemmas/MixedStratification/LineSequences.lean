import Canon.Lemmas.ComplementaryLemmas.MixedStratification.LineFunctors

/-!
# The strata of the projective line

The extension `j_*` from the affine line to the projective line is fully faithful, and so is `j_!`.
The extension `i_*` from the point at infinity restricts to zero on the affine line, its injective
hull has the quotient `j_*`, and it is itself a quotient of `j_*` up to a twist.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits ZeroObject

universe u

variable (k : Type u) [Field k]

/-- The extension `i_*` is zero at the open vertices. -/
theorem subsingleton_extendClosed_opened (V : GradedSpaces k) (n : ℤ) :
    Subsingleton (((extendClosed k).obj V).obj.obj (LineVertex.opened n)) :=
  ModuleCat.subsingleton_of_isZero ((isZero_zero (GradedSpaces k ⥤ ModuleCat.{u} k)).obj V)

/-- The extension `i_*` restricts to zero on the affine line. -/
theorem isZero_openPart_extendClosed (V : GradedSpaces k) :
    IsZero ((openPart k).obj ((extendClosed k).obj V)) :=
  isZero_of_subsingleton k _ fun n => subsingleton_extendClosed_opened k V n.as

/-- A sheaf on the projective line is zero if it is zero at the closed and at the open vertices. -/
theorem isZero_of_parts (X : LineReps k) (h : IsZero ((closedPart k).obj X))
    (h' : IsZero ((openPart k).obj X)) : IsZero X :=
  isZero_of_subsingleton k _ fun
    | .opened n => ModuleCat.subsingleton_of_isZero ((degreePart k n).map_isZero h' :)
    | .closed n => ModuleCat.subsingleton_of_isZero ((degreePart k n).map_isZero h :)

/-- The inclusion of `i_*` in the injective hull is given by the identity of the graded space. -/
theorem isIso_closedToHull_comp_counit (V : GradedSpaces k) :
    IsIso ((closedPart k).map ((closedToHull k).app V) ≫ (closedPartAdj k).counit.app V) :=
  isIso_of_app _ fun n => inferInstanceAs (IsIso (𝟙 (V.obj.obj n)))

instance : IsIso (openPartAdj k).counit :=
  have (V : GradedSpaces k) : IsIso ((openPartAdj k).counit.app V) :=
    isIso_of_app _ fun n => inferInstanceAs (IsIso (𝟙 (V.obj.obj n)))
  NatIso.isIso_of_isIso_app _

instance : IsIso (extendShriekAdj k).unit :=
  have (V : GradedSpaces k) : IsIso ((extendShriekAdj k).unit.app V) :=
    isIso_of_app _ fun n => inferInstanceAs (IsIso (𝟙 (V.obj.obj n)))
  NatIso.isIso_of_isIso_app _

/-- The quotient of the injective hull by `i_*` is `j_*`. -/
theorem shortExact_closedToHull (V : GradedSpaces k) :
    (ShortComplex.mk ((closedToHull k).app V) ((hullToStar k).app V)
      (closedToHull_comp_hullToStar k V)).ShortExact := by
  refine shortExact_of_evalRep _ fun v => ?_
  match v with
  | .opened n =>
    have h := subsingleton_extendClosed_opened k V n
    exact ModuleCat.shortComplex_shortExact _
      (fun x => ⟨fun hx => ⟨0, (map_zero _).trans hx.symm⟩, fun ⟨y, hy⟩ => hy.symm.trans
        ((congrArg _ (h.elim y 0)).trans (map_zero _))⟩)
      (fun _ _ _ => h.elim _ _) Function.surjective_id
  | .closed n =>
    let M := V.obj.obj ⟨n⟩
    let N := V.obj.obj ⟨n + 2⟩
    exact ModuleCat.shortComplex_shortExact _ (Function.Exact.inl_snd (R := k) (M := M) (N := N) :)
      (LinearMap.inl_injective (R := k) (M := M) (M₂ := N) :)
      (LinearMap.snd_surjective (R := k) (M := M) (M₂ := N) :)

/-- The quotient of `j_*` that lives on the point at infinity. -/
def starToClosed (V : GradedSpaces k) :
    (extendStar k).obj V ⟶ (extendClosed k).obj ((gradedTwist k 2).obj V) :=
  lineHom (fun _ => 0) (fun n => 𝟙 (V.obj.obj ⟨n + 2⟩))
    (fun n => (extendStar_map_toClosed V n =≫ _).trans (zero_comp.trans zero_comp.symm))
    (fun _ => ((isZero_zero (GradedSpaces k ⥤ ModuleCat.{u} k)).obj _).eq_of_tgt _ _)

/-- The quotient of `j_*` on the point at infinity is not zero. -/
theorem starToClosed_ne_zero {V : GradedSpaces k} (hV : ¬ IsZero V) : starToClosed k V ≠ 0 :=
  fun h => hV <| isZero_of_subsingleton k V fun n => by
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = ⟨m + 2⟩ := ⟨n.as - 2, Discrete.ext (sub_add_cancel _ _).symm⟩
    exact ModuleCat.subsingleton_of_isZero
      ((IsZero.iff_id_eq_zero _).2 congr(($h).hom.app (LineVertex.closed m)))

end ComplementaryLemmas
