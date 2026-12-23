import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Homotopy pullback squares: flipping, sides that are equivalences, pasting

The elementary calculus of homotopy pullback squares that the assembly uses, for use in proofs.

## Main results

* `CobordismSingularities.Pullback.isHomotopyPullback_flip_iff`
* `CobordismSingularities.Pullback.isHomotopyPullback_iff_of_isWeakEquivalence_right`
* `CobordismSingularities.Pullback.isHomotopyPullback_paste_vert_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat

noncomputable section

namespace CobordismSingularities.Pullback

variable {U V W W' X X' Y Y' Z Z' : SSet.{u}}

/-- For a pullback square of `f` and a Kan fibration `g`, the comparison map from the corner
into the homotopy fibre product of `f` and `g`, by constant paths, is a weak homotopy
equivalence; no condition on the simplicial sets is needed. The homotopy fibre product is the
pullback along `g` of the mapping path space of `f`, onto which `X` includes with a homotopy
inverse, and such inclusions stay weak homotopy equivalences under base change along Kan
fibrations. -/
theorem isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration g] (h : IsPullback a b f g) :
    IsWeakEquivalence (hoPullback.lift h.w) := by
  have hf : f ≫ 𝟙 Z = 𝟙 X ≫ f := by simp
  have hg : g ≫ 𝟙 Z = g ≫ 𝟙 Z := rfl
  have sq : ∀ (g' : Y ⟶ Z) (e : g' ≫ 𝟙 Z = g ≫ 𝟙 Z),
      IsPullback (hoPullback.map (f := f) (g := g') (f' := f) (g' := 𝟙 Z) (𝟙 X) g (𝟙 Z) hf e)
        (hoPullback.snd f g') (hoPullback.snd f (𝟙 Z)) g := by
    intro g' e
    obtain rfl : g' = g ≫ 𝟙 Z := by simpa using e
    exact isPullback_hoPullback_map_snd g f (𝟙 Z)
  have sq' := sq g hg
  have : Fibration (hoPullback.map (f := f) (g := g) (f' := f) (g' := 𝟙 Z) (𝟙 X) g (𝟙 Z) hf hg) :=
    fibration_of_isPullback sq'.flip
  refine isWeakEquivalence_of_isPullback_of_homotopyInverse
    (p := hoPullback.map (f := f) (g := g) (f' := f) (g' := 𝟙 Z) (𝟙 X) g (𝟙 Z) hf hg)
    (f := hoPullback.lift (a := 𝟙 X) (b := f) (f := f) (g := 𝟙 Z) (by simp))
    (hoPullback.fst f (𝟙 Z)) ?_ ?_ (q := a) ?_
  · rw [hoPullback.lift_fst]
  · refine HomotopyClass.mk_eq_of_homotopy
      { h := hoPullback.deformation f
        h₀ := hoPullback.ι₀_deformation f
        h₁ := hoPullback.ι₁_deformation f
        rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · refine IsPullback.of_right ?_ ?_ sq'.flip
    · rw [hoPullback.lift_snd, hoPullback.lift_snd]
      exact h.flip
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.map_fst, hoPullback.lift_fst_assoc, Category.assoc,
          hoPullback.lift_fst]
      · rw [Category.assoc, hoPullback.map_snd, hoPullback.lift_snd_assoc, Category.assoc,
          hoPullback.lift_snd, h.w]
      · rw [Category.assoc, hoPullback.map_path, hoPullback.lift_path_assoc, Category.assoc,
          hoPullback.lift_path, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
          Category.id_comp]

/-- The same with the Kan fibration on the other side: for a pullback square of a Kan fibration
`f` and a map `g`, the comparison map from the corner into the homotopy fibre product of `f` and
`g`, by constant paths, is a weak homotopy equivalence; no condition on the simplicial sets is
needed. Here the homotopy fibre product is the pullback along `f` of the mapping path space of
`g` with the paths ending on `Y`. -/
theorem isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left {a : W ⟶ X}
    {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration f] (h : IsPullback a b f g) :
    IsWeakEquivalence (hoPullback.lift h.w) := by
  have hf : f ≫ 𝟙 Z = f ≫ 𝟙 Z := rfl
  have hg : g ≫ 𝟙 Z = 𝟙 Y ≫ g := by simp
  have sq : ∀ (f' : X ⟶ Z) (e : f' ≫ 𝟙 Z = f ≫ 𝟙 Z),
      IsPullback (hoPullback.map (f := f') (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) e hg)
        (hoPullback.fst f' g) (hoPullback.fst (𝟙 Z) g) f := by
    intro f' e
    obtain rfl : f' = f ≫ 𝟙 Z := by simpa using e
    exact isPullback_hoPullback_map_fst f (𝟙 Z) g
  have sq' := sq f hf
  have : Fibration (hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) hf hg) :=
    fibration_of_isPullback sq'.flip
  refine isWeakEquivalence_of_isPullback_of_homotopyInverse
    (p := hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) hf hg)
    (f := hoPullback.lift (a := g) (b := 𝟙 Y) (f := 𝟙 Z) (g := g) (by simp))
    (hoPullback.snd (𝟙 Z) g) ?_ ?_ (q := b) ?_
  · rw [hoPullback.lift_snd]
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := hoPullback.deformationEnd g
        h₀ := hoPullback.ι₀_deformationEnd g
        h₁ := hoPullback.ι₁_deformationEnd g
        rel := ?_ }).symm
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · refine IsPullback.of_right ?_ ?_ sq'.flip
    · rw [hoPullback.lift_fst, hoPullback.lift_fst]
      exact h
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.map_fst, hoPullback.lift_fst_assoc, Category.assoc,
          hoPullback.lift_fst, h.w]
      · rw [Category.assoc, hoPullback.map_snd, hoPullback.lift_snd_assoc, Category.assoc,
          hoPullback.lift_snd]
      · rw [Category.assoc, hoPullback.map_path, hoPullback.lift_path_assoc, Category.assoc,
          hoPullback.lift_path, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
          Category.id_comp, reassoc_of% h.w]

/-- A square whose right side is the identity of `Z` is a homotopy pullback square exactly when
it commutes and its left side is a weak homotopy equivalence. -/
theorem isHomotopyPullback_id_right_iff (a : W ⟶ X) (b : W ⟶ Z) (f : X ⟶ Z) :
    IsHomotopyPullback a b f (𝟙 Z) ↔ a ≫ f = b ∧ IsWeakEquivalence a := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  have := hR X
  have := hR Z
  have hf : f ≫ η.app Z = η.app X ≫ R.map f := η.naturality f
  have hg : 𝟙 Z ≫ η.app Z = η.app Z ≫ 𝟙 (R.obj Z) := by
    rw [Category.id_comp, Category.comp_id]
  have key : ∀ w₁ : (a ≫ η.app X) ≫ R.map f = (b ≫ η.app Z) ≫ 𝟙 (R.obj Z),
      hoPullback.lift w₁ = (a ≫ η.app X) ≫
        hoPullback.lift (a := 𝟙 (R.obj X)) (b := R.map f) (f := R.map f) (g := 𝟙 (R.obj Z))
          (by simp) := by
    intro w₁
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [hoPullback.lift_fst, Category.assoc, Category.comp_id]
    · rw [hoPullback.lift_snd, Category.assoc, hoPullback.lift_snd, w₁, Category.comp_id]
    · simp only [hoPullback.lift_path, Category.assoc, Category.id_comp]
  have hw₁ : a ≫ f = b ≫ 𝟙 Z →
      (a ≫ η.app X) ≫ R.map f = (b ≫ η.app Z) ≫ 𝟙 (R.obj Z) := by
    intro w
    rw [Category.assoc, ← hf, ← Category.assoc, w, Category.comp_id, Category.comp_id]
  constructor
  · intro h
    have h' := (isHomotopyPullback_iff_of_replacement h.w (hη X) (hη Z) (hη Z) hf hg
      (hw₁ h.w)).1 h
    rw [key] at h'
    exact ⟨by rw [h.w, Category.comp_id], IsWeakEquivalence.of_comp_right (hη X)
      (IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_lift_id (R.map f)) h')⟩
  · rintro ⟨w, ha⟩
    have w' : a ≫ f = b ≫ 𝟙 Z := by rw [w, Category.comp_id]
    refine (isHomotopyPullback_iff_of_replacement w' (hη X) (hη Z) (hη Z) hf hg (hw₁ w')).2 ?_
    rw [key]
    exact (ha.comp (hη X)).comp (isWeakEquivalence_hoPullback_lift_id (R.map f))

/-- Invariance under a weak homotopy equivalence of the first side. Let `e : X' ⟶ X` be a weak
homotopy equivalence. A square with sides `p : W ⟶ X'`, `b`, `e ≫ f`, `g` is a homotopy pullback
square exactly when the square with sides `p ≫ e`, `b`, `f`, `g` is one. -/
theorem isHomotopyPullback_comp_iff_of_isWeakEquivalence {e : X' ⟶ X} (he : IsWeakEquivalence e)
    (p : W ⟶ X') (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsHomotopyPullback p b (e ≫ f) g ↔ IsHomotopyPullback (p ≫ e) b f g := by
  have H : p ≫ e ≫ f = b ≫ g →
      (IsHomotopyPullback p b (e ≫ f) g ↔ IsHomotopyPullback (p ≫ e) b f g) := fun w =>
    isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id W) he
      (isWeakEquivalence_id Y) (isWeakEquivalence_id Z) (Category.id_comp _).symm
      ((Category.comp_id b).trans (Category.id_comp b).symm) (Category.comp_id _)
      ((Category.comp_id g).trans (Category.id_comp g).symm) w (by rw [Category.assoc, w])
  exact ⟨fun h => (H h.w).1 h, fun h => (H (by rw [← Category.assoc, h.w])).2 h⟩

/-- Invariance under a weak homotopy equivalence of the second side. Let `e : Y' ⟶ Y` be a weak
homotopy equivalence. A square with sides `a`, `q : W ⟶ Y'`, `f`, `e ≫ g` is a homotopy pullback
square exactly when the square with sides `a`, `q ≫ e`, `f`, `g` is one. -/
theorem isHomotopyPullback_comp_iff_of_isWeakEquivalence_right {e : Y' ⟶ Y}
    (he : IsWeakEquivalence e) (a : W ⟶ X) (q : W ⟶ Y') (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsHomotopyPullback a q f (e ≫ g) ↔ IsHomotopyPullback a (q ≫ e) f g := by
  have H : a ≫ f = q ≫ e ≫ g →
      (IsHomotopyPullback a q f (e ≫ g) ↔ IsHomotopyPullback a (q ≫ e) f g) := fun w =>
    isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id W)
      (isWeakEquivalence_id X) he (isWeakEquivalence_id Z)
      ((Category.comp_id a).trans (Category.id_comp a).symm) (Category.id_comp _).symm
      ((Category.comp_id f).trans (Category.id_comp f).symm) (Category.comp_id _) w
      (by rw [Category.assoc, w])
  exact ⟨fun h => (H h.w).1 h, fun h => (H (by rw [h.w, Category.assoc])).2 h⟩

/-- The notion does not depend on the order of the two sides into the base: the square with
sides `a`, `b`, `f`, `g` is a homotopy pullback square exactly when the square with sides `b`,
`a`, `g`, `f` is one. The homotopy fibre product is formed with paths from `f x` to `g y`, and
the other order uses paths from `g y` to `f x`; so the direction of the paths is immaterial.
This rests on the replacement by Kan complexes: for the two vertices of `Δ[1]` itself the
path-space fibre product in one order is empty and in the other it is not. -/
theorem isHomotopyPullback_flip_iff (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsHomotopyPullback a b f g ↔ IsHomotopyPullback b a g f := by
  -- the case of Kan complexes
  have key : ∀ {W X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
      (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
      IsHomotopyPullback a b f g → IsHomotopyPullback b a g f := by
    intro W X Y Z _ _ _ a b f g h
    -- replace `g` by a Kan fibration `p` out of its mapping path space
    have hj := isWeakEquivalence_hoPullback_lift_id_left g
    have hjp : hoPullback.lift (a := g) (b := 𝟙 Y) (f := 𝟙 Z) (g := g) (by simp) ≫
        hoPullback.fst (𝟙 Z) g = g := hoPullback.lift_fst _
    have := fibration_hoPullback_fst (𝟙 Z) g
    have := kanComplex_hoPullback (𝟙 Z) g
    rw [← hjp] at h ⊢
    have h1 := (isHomotopyPullback_comp_iff_of_isWeakEquivalence_right hj a b f
      (hoPullback.fst (𝟙 Z) g)).1 h
    refine (isHomotopyPullback_comp_iff_of_isWeakEquivalence hj b a (hoPullback.fst (𝟙 Z) g) f).2
      ?_
    -- both squares are compared with the pullback of `f` and `p`
    have hQ := IsPullback.of_hasPullback f (hoPullback.fst (𝟙 Z) g)
    have hc1 := isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration hQ
    have hc2 := isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left hQ.flip
    have e1 : pullback.lift a _ h1.w ≫ hoPullback.lift hQ.w = hoPullback.lift h1.w := by
      rw [hoPullback.comp_lift]
      exact hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have hc : IsWeakEquivalence (pullback.lift a _ h1.w) :=
      IsWeakEquivalence.of_comp_right hc1 (e1 ▸ h1.isWeakEquivalence_lift)
    have e2 : pullback.lift a _ h1.w ≫ hoPullback.lift hQ.flip.w = hoPullback.lift h1.w.symm := by
      rw [hoPullback.comp_lift]
      exact hoPullback.lift_congr _ (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    exact .of_isWeakEquivalence_lift h1.w.symm (e2 ▸ hc.comp hc2)
  -- the general case, by a functorial replacement by Kan complexes
  obtain ⟨R, hR, -, hRpb⟩ := exists_functor_isHomotopyPullback_map_iff.{u}
  have := hR X
  have := hR Y
  have := hR Z
  exact ⟨fun h => (hRpb b a g f h.w.symm).2 (key _ _ _ _ ((hRpb a b f g h.w).1 h)),
    fun h => (hRpb a b f g h.w.symm).2 (key _ _ _ _ ((hRpb b a g f h.w).1 h))⟩

/-- A square whose side `g : Y ⟶ Z` into the base is a weak homotopy equivalence is a homotopy
pullback square exactly when it commutes and the opposite side `a : W ⟶ X` is a weak homotopy
equivalence. -/
theorem isHomotopyPullback_iff_of_isWeakEquivalence_right (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z)
    {g : Y ⟶ Z} (hg : IsWeakEquivalence g) :
    IsHomotopyPullback a b f g ↔ a ≫ f = b ≫ g ∧ IsWeakEquivalence a := by
  have h := isHomotopyPullback_comp_iff_of_isWeakEquivalence_right hg a b f (𝟙 Z)
  rw [Category.comp_id] at h
  rw [h, isHomotopyPullback_id_right_iff]

/-- The same with the Kan fibration on the other side into the base. -/
theorem isHomotopyPullback_of_isPullback_of_fibration_left [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [Fibration f] (h : IsPullback a b f g) : IsHomotopyPullback a b f g :=
  .of_isWeakEquivalence_lift h.w
    (isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left h)

/-- Pasting of homotopy pullback squares. Let the square with sides `a : W ⟶ X`, `b : W ⟶ Y`,
`f`, `g` be a homotopy pullback square, and let the square with sides `c : V ⟶ W`, `d : V ⟶ U`,
`b`, `h : U ⟶ Y` commute. Then this second square is a homotopy pullback square exactly when
the composite rectangle, with sides `c ≫ a`, `d`, `f`, `h ≫ g`, is one. -/
theorem isHomotopyPullback_paste_iff {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hR : IsHomotopyPullback a b f g) {c : V ⟶ W} {d : V ⟶ U} {h : U ⟶ Y}
    (wL : c ≫ b = d ≫ h) :
    IsHomotopyPullback c d b h ↔ IsHomotopyPullback (c ≫ a) d f (h ≫ g) := by
  -- the case of Kan complexes
  have key : ∀ {U V W X Y Z : SSet.{u}} [SSet.KanComplex U] [SSet.KanComplex W]
      [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y}
      {f : X ⟶ Z} {g : Y ⟶ Z} (_ : IsHomotopyPullback a b f g) {c : V ⟶ W} {d : V ⟶ U}
      {h : U ⟶ Y} (_ : c ≫ b = d ≫ h),
      IsHomotopyPullback c d b h ↔ IsHomotopyPullback (c ≫ a) d f (h ≫ g) := by
    intro U V W X Y Z _ _ _ _ _ a b f g hR c d h wL
    have w : (c ≫ a) ≫ f = d ≫ h ≫ g := by
      rw [Category.assoc, hR.w, ← Category.assoc, wL, Category.assoc]
    have := kanComplex_hoPullback f g
    have := fibration_hoPullback_snd f g
    -- the side `b` is replaced by the Kan fibration from the homotopy fibre product of `f`, `g`
    have h1 := isHomotopyPullback_comp_iff_of_isWeakEquivalence hR.isWeakEquivalence_lift c d
      (hoPullback.snd f g) h
    rw [hoPullback.lift_snd] at h1
    -- the homotopy fibre product of `f` and `h ≫ g` is the pullback of that fibration along `h`
    have sq := isPullback_hoPullback_map_snd h f g
    have hQ := isHomotopyPullback_of_isPullback_of_fibration_left sq
    have w2 : (c ≫ hoPullback.lift hR.w) ≫ hoPullback.snd f g = d ≫ h := by
      rw [Category.assoc, hoPullback.lift_snd, wL]
    have e : hoPullback.lift w ≫ hoPullback.lift sq.w = hoPullback.lift w2 := by
      rw [hoPullback.comp_lift]
      refine hoPullback.lift_congr _ ?_ (hoPullback.lift_snd _)
      rw [hoPullback.lift_map, hoPullback.comp_lift]
      exact hoPullback.lift_congr _ (Category.comp_id _) wL.symm
    rw [h1, isHomotopyPullback_iff w2, isHomotopyPullback_iff w, ← e]
    exact ⟨fun h2 => IsWeakEquivalence.of_comp_right hQ.isWeakEquivalence_lift h2,
      fun h2 => h2.comp hQ.isWeakEquivalence_lift⟩
  -- the general case, by a functorial replacement by Kan complexes
  obtain ⟨R, hK, -, hRpb⟩ := exists_functor_isHomotopyPullback_map_iff.{u}
  have := hK U
  have := hK W
  have := hK X
  have := hK Y
  have := hK Z
  have w : (c ≫ a) ≫ f = d ≫ h ≫ g := by
    rw [Category.assoc, hR.w, ← Category.assoc, wL, Category.assoc]
  have wL' : R.map c ≫ R.map b = R.map d ≫ R.map h := by
    rw [← R.map_comp, wL, R.map_comp]
  have h2 := key ((hRpb a b f g hR.w).1 hR) wL'
  rw [← R.map_comp, ← R.map_comp] at h2
  rw [hRpb c d b h wL, hRpb (c ≫ a) d f (h ≫ g) w]
  exact h2

/-- Pasting in the other direction. Let the square with sides `b : W ⟶ Y`, `a : W ⟶ X`, `g`,
`f` be a homotopy pullback square, and let the square with sides `c : V ⟶ U`, `d : V ⟶ W`,
`h : U ⟶ Y`, `b` commute. Then this second square is a homotopy pullback square exactly when
the composite rectangle, with sides `c`, `d ≫ a`, `h ≫ g`, `f`, is one. -/
theorem isHomotopyPullback_paste_vert_iff {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hR : IsHomotopyPullback b a g f) {c : V ⟶ U} {d : V ⟶ W} {h : U ⟶ Y}
    (wL : c ≫ h = d ≫ b) :
    IsHomotopyPullback c d h b ↔ IsHomotopyPullback c (d ≫ a) (h ≫ g) f := by
  rw [isHomotopyPullback_flip_iff c d h b, isHomotopyPullback_flip_iff c (d ≫ a) (h ≫ g) f]
  exact isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 hR) wL.symm

end CobordismSingularities.Pullback

end
