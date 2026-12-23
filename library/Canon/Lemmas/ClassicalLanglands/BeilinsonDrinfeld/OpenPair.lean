import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Covers by two open pieces in schemes over a base

Two open immersions over `B` with jointly surjective images form an open pair. Maps out of the
target are determined by, and glued from, maps on the two pieces, cartesian squares may be tested
on the two pieces, and two schemes over `B` with a common open subscheme can be glued to an open
pair.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry

variable {B : Scheme.{u}} {A C D P Z : Over B}

/-- Two open immersions into `P` over `B` whose images cover `P`. -/
structure IsOpenPair (a : A ⟶ P) (c : C ⟶ P) : Prop where
  /-- The first piece is open. -/
  left : IsOpenImmersion a.left
  /-- The second piece is open. -/
  right : IsOpenImmersion c.left
  /-- The pieces cover. -/
  covers : ∀ x : P.left, (∃ y, a.left y = x) ∨ ∃ y, c.left y = x

/-- Exchanging the pieces. -/
theorem IsOpenPair.symm {a : A ⟶ P} {c : C ⟶ P} (h : IsOpenPair a c) : IsOpenPair c a :=
  ⟨h.right, h.left, fun x => (h.covers x).symm⟩

/-- The open cover by the two pieces. -/
abbrev IsOpenPair.cover {a : A ⟶ P} {c : C ⟶ P} (h : IsOpenPair a c) : P.left.OpenCover :=
  Scheme.Cover.mkOfCovers (Bool : Type) (fun b => bif b then A.left else C.left)
    (fun b => match b with
      | true => a.left
      | false => c.left)
    (fun x => (h.covers x).elim (fun ⟨y, hy⟩ => ⟨true, y, hy⟩) fun ⟨y, hy⟩ => ⟨false, y, hy⟩)
    (fun b => match b with
      | true => h.left
      | false => h.right)

/-- Maps out of the target of an open pair are determined on the pieces. -/
theorem IsOpenPair.hom_ext {a : A ⟶ P} {c : C ⟶ P} (h : IsOpenPair a c) {f g : P ⟶ Z}
    (ha : a ≫ f = a ≫ g) (hc : c ≫ f = c ≫ g) : f = g :=
  Over.OverMorphism.ext (h.cover.hom_ext _ _ fun b => match b with
    | true => congrArg CommaMorphism.left ha
    | false => congrArg CommaMorphism.left hc)

/-- Maps on the pieces which agree on their intersection glue. -/
theorem IsOpenPair.exists_desc {a : A ⟶ P} {c : C ⟶ P} (h : IsOpenPair a c) {i : D ⟶ A}
    {i' : D ⟶ C} (hD : IsPullback i i' a c) (fa : A ⟶ Z) (fc : C ⟶ Z)
    (w : i ≫ fa = i' ≫ fc) : ∃ f : P ⟶ Z, a ≫ f = fa ∧ c ≫ f = fc := by
  have := h.left
  have := h.right
  have hD' : IsPullback i.left i'.left a.left c.left := hD.map (Over.forget B)
  have wA : pullback.fst a.left c.left ≫ fa.left = pullback.snd a.left c.left ≫ fc.left := by
    rw [← hD'.isoPullback_inv_fst, ← hD'.isoPullback_inv_snd, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (congrArg CommaMorphism.left w)
  let F : ∀ b, h.cover.X b ⟶ Z.left := fun b => match b with
    | true => fa.left
    | false => fc.left
  have hF : ∀ b b', pullback.fst (h.cover.f b) (h.cover.f b') ≫ F b =
      pullback.snd _ _ ≫ F b' := by
    intro b b'
    match b, b' with
    | true, true =>
      show pullback.fst a.left a.left ≫ fa.left = _
      rw [fst_eq_snd_of_mono_eq]; rfl
    | true, false => exact wA
    | false, true =>
      show pullback.fst c.left a.left ≫ fc.left = pullback.snd c.left a.left ≫ fa.left
      rw [← cancel_epi (pullbackSymmetry a.left c.left).hom, pullbackSymmetry_hom_comp_fst_assoc,
        pullbackSymmetry_hom_comp_snd_assoc, wA]
    | false, false =>
      show pullback.fst c.left c.left ≫ fc.left = _
      rw [fst_eq_snd_of_mono_eq]; rfl
  let f := h.cover.glueMorphisms F hF
  have hf : f ≫ Z.hom = P.hom := h.cover.hom_ext _ _ fun b => match b with
    | true => by
      exact (Scheme.Cover.ι_glueMorphisms_assoc _ F hF true Z.hom).trans
        ((Over.w fa).trans (Over.w a).symm)
    | false => by
      exact (Scheme.Cover.ι_glueMorphisms_assoc _ F hF false Z.hom).trans
        ((Over.w fc).trans (Over.w c).symm)
  exact ⟨Over.homMk f hf, Over.OverMorphism.ext (Scheme.Cover.ι_glueMorphisms _ F hF true),
    Over.OverMorphism.ext (Scheme.Cover.ι_glueMorphisms _ F hF false)⟩

/-- The inverse image of an open pair is an open pair. -/
theorem IsOpenPair.of_isPullback {A' C' P' : Over B} {a : A ⟶ P} {c : C ⟶ P}
    (h : IsOpenPair a c) {q : P' ⟶ P} {a' : A' ⟶ P'} {qa : A' ⟶ A} {c' : C' ⟶ P'} {qc : C' ⟶ C}
    (ha : IsPullback a' qa q a) (hc : IsPullback c' qc q c) : IsOpenPair a' c' := by
  have ha' : IsPullback qa.left a'.left a.left q.left := (ha.map (Over.forget B)).flip
  have hc' : IsPullback qc.left c'.left c.left q.left := (hc.map (Over.forget B)).flip
  refine ⟨MorphismProperty.of_isPullback ha' h.left, MorphismProperty.of_isPullback hc' h.right,
    fun x => ?_⟩
  rcases h.covers (q.left x) with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback ha' y x hy
    exact .inl ⟨z, hz⟩
  · obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback hc' y x hy
    exact .inr ⟨z, hz⟩

/-- A square over open immersions is cartesian when the preimage of the open piece is the open
piece. -/
theorem isPullback_of_preimage {A' : Over B} {i' : A' ⟶ Z} {q : A' ⟶ A} {f : Z ⟶ P} {i : A ⟶ P}
    [IsOpenImmersion i'.left] [IsOpenImmersion i.left] (w : i' ≫ f = q ≫ i)
    (h : ∀ (z : Z.left) (y : A.left), i.left y = f.left z → ∃ z', i'.left z' = z) :
    IsPullback i' q f i := by
  have w' : i'.left ≫ f.left = q.left ≫ i.left := congrArg CommaMorphism.left w
  refine IsPullback.of_map_of_faithful (Over.forget B) ?_
  refine (IsOpenImmersion.isPullback q.left i'.left i.left f.left w' ?_).flip
  ext z
  constructor
  · rintro ⟨y, hy⟩
    exact h z y hy
  · rintro ⟨z', rfl⟩
    exact ⟨q.left z', congr($w' z').symm⟩

/-- A commutative square is cartesian if it is so over both pieces of an open pair of one of its
lower corners. -/
theorem IsOpenPair.isPullback {S S' X X' A₁ C₁ : Over B} {a : A ⟶ S'} {c : C ⟶ S'}
    (h : IsOpenPair a c) {f' : X' ⟶ X} {g' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (w : f' ≫ f = g' ≫ g)
    {xa : A₁ ⟶ X'} {ua : A₁ ⟶ A} (ha : IsPullback xa ua g' a)
    (ha' : IsPullback (xa ≫ f') ua f (a ≫ g))
    {xc : C₁ ⟶ X'} {uc : C₁ ⟶ C} (hc : IsPullback xc uc g' c)
    (hc' : IsPullback (xc ≫ f') uc f (c ≫ g)) : IsPullback f' g' f g := by
  let m : X' ⟶ pullback f g := pullback.lift f' g' w
  have key : ∀ {A A₁ : Over B} {a : A ⟶ S'} {xa : A₁ ⟶ X'} {ua : A₁ ⟶ A},
      IsPullback xa ua g' a → IsPullback (xa ≫ f') ua f (a ≫ g) →
      ∃ ρ : pullback f (a ≫ g) ⟶ pullback f g,
        IsPullback ρ (pullback.snd f (a ≫ g)) (pullback.snd f g) a ∧
        ∃ e : A₁ ⟶ pullback f (a ≫ g), IsIso e ∧ IsPullback xa e m ρ := by
    intro A A₁ a xa ua ha ha'
    let ρ : pullback f (a ≫ g) ⟶ pullback f g :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a)
        (by rw [pullback.condition, Category.assoc])
    have hρ : IsPullback ρ (pullback.snd f (a ≫ g)) (pullback.snd f g) a :=
      IsPullback.of_right (by rw [pullback.lift_fst]; exact IsPullback.of_hasPullback f (a ≫ g))
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f g)
    refine ⟨ρ, hρ, ha'.isoPullback.hom, inferInstance, ?_⟩
    have he : ha'.isoPullback.hom ≫ ρ = xa ≫ m := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
          IsPullback.isoPullback_hom_fst]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
          IsPullback.isoPullback_hom_snd_assoc, ha.w]
    refine IsPullback.of_bot (v₂₁ := pullback.snd f (a ≫ g)) ?_ he.symm hρ
    rw [IsPullback.isoPullback_hom_snd, pullback.lift_snd]
    exact ha
  obtain ⟨ρa, hρa, ea, _, hea⟩ := key ha ha'
  obtain ⟨ρc, hρc, ec, _, hec⟩ := key hc hc'
  have hp : IsOpenPair ρa ρc := h.of_isPullback hρa hρc
  have : IsIso m.left := by
    show MorphismProperty.isomorphisms Scheme m.left
    refine IsZariskiLocalAtTarget.of_openCover hp.cover fun b => ?_
    match b with
    | true =>
      have : IsPullback xa.left ea.left m.left ρa.left := hea.map (Over.forget B)
      show IsIso (pullback.snd m.left ρa.left)
      rw [← this.isoPullback_inv_snd]
      have : IsIso ((Over.forget B).map ea) := inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance this
    | false =>
      have : IsPullback xc.left ec.left m.left ρc.left := hec.map (Over.forget B)
      show IsIso (pullback.snd m.left ρc.left)
      rw [← this.isoPullback_inv_snd]
      have : IsIso ((Over.forget B).map ec) := inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance this
  have : IsIso ((Over.forget B).map m) := this
  have : IsIso m := isIso_of_reflects_iso m (Over.forget B)
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso m) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- Two schemes over `B` with a common open subscheme glue to an open pair. -/
theorem exists_isOpenPair (i : D ⟶ A) (i' : D ⟶ C) [IsOpenImmersion i.left]
    [IsOpenImmersion i'.left] :
    ∃ (Q : Over B) (a : A ⟶ Q) (c : C ⟶ Q), IsOpenPair a c ∧ IsPullback i i' a c := by
  let F := span i.left i'.left
  have : ∀ {j j' : WalkingSpan} (f : j ⟶ j'), IsOpenImmersion (F.map f) := by
    intro j j' f
    cases f with
    | id =>
      show IsOpenImmersion (F.map (𝟙 j))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    | init k => cases k <;> assumption
  let s : Cocone F := PushoutCocone.mk A.hom C.hom ((Over.w i).trans (Over.w i').symm)
  let Q : Over B := Over.mk (colimit.desc F s)
  let a : A ⟶ Q := Over.homMk (colimit.ι F WalkingSpan.left) (colimit.ι_desc s _)
  let c : C ⟶ Q := Over.homMk (colimit.ι F WalkingSpan.right) (colimit.ι_desc s _)
  have : IsOpenImmersion a.left := inferInstanceAs (IsOpenImmersion (colimit.ι F WalkingSpan.left))
  have : IsOpenImmersion c.left :=
    inferInstanceAs (IsOpenImmersion (colimit.ι F WalkingSpan.right))
  have w : i ≫ a = i' ≫ c := Over.OverMorphism.ext
    ((colimit.w F WalkingSpan.Hom.fst).trans (colimit.w F WalkingSpan.Hom.snd).symm)
  refine ⟨Q, a, c, ⟨inferInstance, inferInstance, fun x => ?_⟩,
    isPullback_of_preimage w fun x y hxy => ?_⟩
  · obtain ⟨j, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
    rcases j with _ | _ | _
    · refine .inl ⟨i.left y, ?_⟩
      exact congr($(colimit.w F WalkingSpan.Hom.fst) y)
    · exact .inl ⟨y, rfl⟩
    · exact .inr ⟨y, rfl⟩
  · obtain ⟨k, fl, fr, z, hl, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).1 hxy.symm
    rcases k with _ | _ | _
    · cases fl
      exact ⟨z, hl⟩
    · cases fr
    · cases fl

end BeilinsonDrinfeldGrassmannian
