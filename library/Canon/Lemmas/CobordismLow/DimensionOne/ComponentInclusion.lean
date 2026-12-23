import Canon.HigherCat.HoArrow
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Inclusions of unions of path components

A map of simplicial sets is a component inclusion when it is injective and its image contains
each simplex that has a vertex in it, that is, when it identifies its source with a union of path
components of its target. A map into the target whose vertices lie in the image lifts, and so does
a homotopy between two such maps. So restricting a weak homotopy equivalence of Kan complexes to
matching unions of components gives one, homotopy pullback squares restrict likewise, and a map
of simplicial spaces that is a component inclusion in levels zero and one and contains every
arrow between its objects gives weak homotopy equivalences of spaces of arrows.

## Main statements

* `CobordismLow.DualLink.IsComponentInclusion.kanComplex`
* `CobordismLow.DualLink.IsComponentInclusion.isWeakEquivalence`
* `CobordismLow.DualLink.IsComponentInclusion.isHomotopyPullback`
* `CobordismLow.DualLink.IsComponentInclusion.isWeakEquivalence_pi_lift`
* `CobordismLow.DualLink.isWeakEquivalence_mapSpace_map_of_componentInclusion`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace CobordismLow.DualLink

/-- A map of simplicial sets is a component inclusion when it is injective in every degree and
every simplex of the target with a vertex in the image is itself in the image. -/
structure IsComponentInclusion {A X : SSet.{u}} (i : A ⟶ X) : Prop where
  injective : ∀ l, Function.Injective (i.app l)
  mem_range : ∀ {m : ℕ} (s : X _⦋m⦌) (v : ⦋0⦌ ⟶ ⦋m⦌),
    X.map v.op s ∈ Set.range (i.app (op ⦋0⦌)) → s ∈ Set.range (i.app (op ⦋m⦌))

/-- Maps with the same homotopy class send a vertex into the same path component. -/
private theorem π₀_mk_app_eq {T X : SSet.{u}} {f g : T ⟶ X}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) (t : T _⦋0⦌) :
    SSet.π₀.mk (f.app (op ⦋0⦌) t) = SSet.π₀.mk (g.app (op ⦋0⦌) t) := by
  let φ : X ⟶ discrete.obj (SSet.π₀ X) := discreteHomEquiv.symm id
  have h' : f ≫ φ = g ≫ φ :=
    eq_of_homotopyClass_mk_eq_discrete (HomotopyClass.mk_comp_congr_left h φ)
  have := congrFun (congrArg discreteHomEquiv h') (SSet.π₀.mk t)
  rwa [discreteHomEquiv_comp, discreteHomEquiv_comp, Equiv.apply_symm_apply] at this

/-- The full simplicial subset on a union of path components is included by a component
inclusion. -/
theorem isComponentInclusion_fullSubcomplex {X : SSet.{u}} (P : Set (X _⦋0⦌))
    (hP : ∀ x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ P → y ∈ P) :
    IsComponentInclusion (InfinityCat.fullSubcomplex X P).ι where
  injective _ := Subtype.val_injective
  mem_range := by
    rintro m s v ⟨⟨a, ha⟩, rfl : a = _⟩
    refine ⟨⟨s, fun w => ?_⟩, rfl⟩
    rw [SimplexCategory.eq_const_of_zero v] at ha
    rw [SimplexCategory.eq_const_of_zero w]
    exact hP _ _ (π₀_mk_vertex_eq s _ _)
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ha)

namespace IsComponentInclusion

variable {A X : SSet.{u}} {i : A ⟶ X}

/-- A component inclusion is a monomorphism. -/
theorem mono (hi : IsComponentInclusion i) : Mono i :=
  have : ∀ l, Mono (i.app l) := fun l => (mono_iff_injective _).2 (hi.injective l)
  NatTrans.mono_of_mono_app i

/-- The image of a component inclusion contains every vertex in the path component of one of its
vertices. -/
theorem mem_range_of_π₀_eq (hi : IsComponentInclusion i) {x y : X _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    x ∈ Set.range (i.app (op ⦋0⦌)) ↔ y ∈ Set.range (i.app (op ⦋0⦌)) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y h =>
    obtain ⟨e⟩ := h
    have hface : ∀ j : Fin 2, e.edge ∈ Set.range (i.app (op ⦋1⦌)) →
        X.map (SimplexCategory.δ j).op e.edge ∈ Set.range (i.app (op ⦋0⦌)) := by
      rintro j ⟨a, ha⟩
      exact ⟨A.map (SimplexCategory.δ j).op a, by rw [NatTrans.naturality_apply, ha]⟩
    constructor
    · intro hx
      rw [← e.tgt_eq]
      exact hface 0 (hi.mem_range _ (SimplexCategory.δ 1) (e.src_eq.symm ▸ hx))
    · intro hy
      rw [← e.src_eq]
      exact hface 1 (hi.mem_range _ (SimplexCategory.δ 0) (e.tgt_eq.symm ▸ hy))
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A map whose vertices lie in the image of a component inclusion lifts along it. -/
theorem exists_lift (hi : IsComponentInclusion i) {T : SSet.{u}} (h : T ⟶ X)
    (hh : ∀ t : T _⦋0⦌, h.app (op ⦋0⦌) t ∈ Set.range (i.app (op ⦋0⦌))) :
    ∃ k : T ⟶ A, k ≫ i = h := by
  have key : ∀ l (t : T.obj l), h.app l t ∈ Set.range (i.app l) := by
    intro l t
    induction l using Opposite.rec with | _ l
    induction l using SimplexCategory.rec with | _ m
    refine hi.mem_range _ (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ?_
    rw [← NatTrans.naturality_apply]
    exact hh _
  choose k hk using key
  refine ⟨{ app := fun l => ↾(k l), naturality := fun l l' θ => ?_ }, ?_⟩
  · ext t
    refine hi.injective l' ?_
    change i.app l' (k l' (T.map θ t)) = i.app l' (A.map θ (k l t))
    rw [hk, NatTrans.naturality_apply, NatTrans.naturality_apply, hk]
  · ext l t
    exact hk l t

/-- A component inclusion that is surjective on vertices is an isomorphism. -/
theorem isIso (hi : IsComponentInclusion i)
    (h : ∀ x : X _⦋0⦌, x ∈ Set.range (i.app (op ⦋0⦌))) : IsIso i := by
  obtain ⟨k, hk⟩ := hi.exists_lift (𝟙 X) h
  have := hi.mono
  exact ⟨k, (cancel_mono i).1 (by rw [Category.assoc, hk, Category.comp_id, Category.id_comp]),
    hk⟩

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The source of a component inclusion into a Kan complex is a Kan complex. -/
theorem kanComplex {A K : SSet.{u}} {i : A ⟶ K} (hi : IsComponentInclusion i) [SSet.KanComplex K] :
    SSet.KanComplex A := by
  have := hi.mono
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro B B' j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  constructor
  intro f g sq
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (f ≫ i)
  obtain ⟨j, hj⟩ := exists_ne k
  have hface : K.map (SimplexCategory.δ j).op (SSet.yonedaEquiv σ) =
      i.app _ (f.app _ (SSet.horn.face k j hj)) := by
    have e₁ : Λ[n + 1, k].ι.app _ (SSet.horn.face k j hj) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ j) := by
      rw [SSet.horn.face, ← SSet.yonedaEquiv_comp]
      rfl
    have e₂ : SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ σ) =
        K.map (SimplexCategory.δ j).op (SSet.yonedaEquiv σ) := by
      have h := SSet.stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv σ) j
      rw [Equiv.symm_apply_apply] at h
      rw [h, Equiv.apply_symm_apply]
      rfl
    have h := congrArg (fun ψ => ψ.app _ (SSet.horn.face k j hj)) hσ
    simp only [NatTrans.comp_app] at h
    rw [← e₂, SSet.yonedaEquiv_comp, ← e₁]
    exact h.symm
  obtain ⟨a, ha⟩ := hi.mem_range (SSet.yonedaEquiv σ)
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.δ j) (by
      rw [op_comp, Functor.map_comp_apply, hface, ← NatTrans.naturality_apply]
      exact Set.mem_range_self _)
  have hl : SSet.yonedaEquiv.symm a ≫ i = σ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha]
  exact ⟨⟨{ l := SSet.yonedaEquiv.symm a
            fac_left := by rw [← cancel_mono i, Category.assoc, hl, hσ]
            fac_right := by apply Limits.IsTerminal.hom_ext Limits.terminalIsTerminal }⟩⟩

/-- Two maps into a union of components of a Kan complex that are homotopic there are homotopic
in it. -/
theorem homotopyClass_eq (hi : IsComponentInclusion i) [SSet.KanComplex X] {T : SSet.{u}}
    {f g : T ⟶ A} (h : HomotopyClass.mk (f ≫ i) = HomotopyClass.mk (g ≫ i)) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h
  have := hi.mono
  obtain ⟨k, hk⟩ := hi.exists_lift H.h (by
    rintro ⟨t, c⟩
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective c
    fin_cases j
    · exact ⟨f.app _ t, (congrArg (fun k : T ⟶ X => k.app (op ⦋0⦌) t) H.h₀).symm⟩
    · exact ⟨g.app _ t, (congrArg (fun k : T ⟶ X => k.app (op ⦋0⦌) t) H.h₁).symm⟩)
  refine HomotopyClass.mk_eq_of_homotopy { h := k, h₀ := ?_, h₁ := ?_, rel := ?_ }
  · exact (cancel_mono i).1 (by simp [hk])
  · exact (cancel_mono i).1 (by simp [hk])
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- A weak homotopy equivalence of Kan complexes restricts to a weak homotopy equivalence from
the union of the components that it sends into a union of components of its target. -/
theorem isWeakEquivalence {Y B : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {j : B ⟶ Y} {f : X ⟶ Y} {f' : A ⟶ B} (hi : IsComponentInclusion i)
    (hj : IsComponentInclusion j) (e : f' ≫ j = i ≫ f)
    (hcart : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x ∈ Set.range (j.app (op ⦋0⦌)) →
      x ∈ Set.range (i.app (op ⦋0⦌)))
    (hf : IsWeakEquivalence f) : IsWeakEquivalence f' := by
  obtain ⟨g, hfg, hgf⟩ := hf.exists_homotopyInverse
  obtain ⟨g', hg'⟩ := hi.exists_lift (j ≫ g) (fun b =>
    hcart _ ((hj.mem_range_of_π₀_eq (π₀_mk_app_eq hgf (j.app (op ⦋0⦌) b))).2 ⟨b, rfl⟩))
  refine isWeakEquivalence_of_homotopyInverse f' g' (hi.homotopyClass_eq ?_)
    (hj.homotopyClass_eq ?_)
  · rw [Category.assoc, hg', ← Category.assoc, e, Category.assoc, Category.id_comp]
    simpa using HomotopyClass.mk_comp_congr_right i hfg
  · rw [Category.assoc, e, ← Category.assoc, hg', Category.assoc, Category.id_comp]
    simpa using HomotopyClass.mk_comp_congr_right j hgf

/-- An isomorphism is a component inclusion. -/
theorem of_isIso (e : A ⟶ X) [IsIso e] : IsComponentInclusion e where
  injective _ := (mono_iff_injective _).1 inferInstance
  mem_range s _ _ := (epi_iff_surjective _).1 inferInstance s

/-- A product of two component inclusions is a component inclusion. -/
theorem tensorHom {Y B : SSet.{u}} {j : B ⟶ Y} (hi : IsComponentInclusion i)
    (hj : IsComponentInclusion j) : IsComponentInclusion (i ⊗ₘ j) where
  injective l := fun _ _ h =>
    Prod.ext (hi.injective l (congrArg Prod.fst h)) (hj.injective l (congrArg Prod.snd h))
  mem_range := by
    rintro m ⟨s, t⟩ v ⟨⟨a, b⟩, h⟩
    obtain ⟨a', ha⟩ := hi.mem_range s v ⟨a, congrArg Prod.fst h⟩
    obtain ⟨b', hb⟩ := hj.mem_range t v ⟨b, congrArg Prod.snd h⟩
    exact ⟨(a', b'), Prod.ext ha hb⟩

section hoPullback

variable {X Y Z X' Y' Z' T : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
  {iX : X' ⟶ X} {iY : Y' ⟶ Y} {iZ : Z' ⟶ Z}

/-- A map into a homotopy fibre product whose two projections lift along component inclusions of
cospans lifts to the homotopy fibre product of the components. -/
theorem exists_lift_hoPullback (hX : IsComponentInclusion iX) (hY : IsComponentInclusion iY)
    (hZ : IsComponentInclusion iZ) (ef : f' ≫ iZ = iX ≫ f) (eg : g' ≫ iZ = iY ≫ g)
    (φ : T ⟶ hoPullback f g)
    (h₁ : ∀ t : T _⦋0⦌, (φ ≫ hoPullback.fst f g).app (op ⦋0⦌) t ∈
      Set.range (iX.app (op ⦋0⦌)))
    (h₂ : ∀ t : T _⦋0⦌, (φ ≫ hoPullback.snd f g).app (op ⦋0⦌) t ∈
      Set.range (iY.app (op ⦋0⦌))) :
    ∃ ψ : T ⟶ hoPullback f' g', ψ ≫ hoPullback.map iX iY iZ ef eg = φ := by
  have := hZ.mono
  obtain ⟨a, ha⟩ := hX.exists_lift _ h₁
  obtain ⟨b, hb⟩ := hY.exists_lift _ h₂
  have h₀ : pathSpace.incl T 0 ≫ MonoidalClosed.uncurry (φ ≫ hoPullback.path f g) =
      (a ≫ f') ≫ iZ := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, ← Category.assoc, ← ha,
      Category.assoc, ← ef, Category.assoc]
  have h₁' : pathSpace.incl T 1 ≫ MonoidalClosed.uncurry (φ ≫ hoPullback.path f g) =
      (b ≫ g') ≫ iZ := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc, ← hb,
      Category.assoc, ← eg, Category.assoc]
  obtain ⟨P, hP⟩ := hZ.exists_lift (MonoidalClosed.uncurry (φ ≫ hoPullback.path f g)) (by
    rintro ⟨c, t⟩
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective c
    fin_cases j
    · refine ⟨(a ≫ f').app _ t, (congrArg (fun k : T ⟶ Z => k.app (op ⦋0⦌) t) h₀).symm.trans ?_⟩
      simp [pathSpace.incl]
      rfl
    · refine ⟨(b ≫ g').app _ t, (congrArg (fun k : T ⟶ Z => k.app (op ⦋0⦌) t) h₁').symm.trans ?_⟩
      simp [pathSpace.incl]
      rfl)
  have hev : ∀ (k : T ⟶ Z') (j : Fin 2),
      pathSpace.incl T j ≫ MonoidalClosed.uncurry (φ ≫ hoPullback.path f g) = k ≫ iZ →
      k = MonoidalClosed.curry P ≫ pathSpace.ev Z' j := by
    intro k j hk
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    exact ((cancel_mono iZ).1 (by rw [Category.assoc, hP, hk])).symm
  refine ⟨hoPullback.mk a b (MonoidalClosed.curry P) (hev _ 0 h₀) (hev _ 1 h₁'),
    hoPullback.hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, ha]
  · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, hb]
  · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hP]

/-- A map of cospans by component inclusions induces a component inclusion of homotopy fibre
products. -/
theorem hoPullback_map (hX : IsComponentInclusion iX) (hY : IsComponentInclusion iY)
    (hZ : IsComponentInclusion iZ) (ef : f' ≫ iZ = iX ≫ f) (eg : g' ≫ iZ = iY ≫ g) :
    IsComponentInclusion (hoPullback.map iX iY iZ ef eg) where
  injective := by
    have := hX.mono
    have := hY.mono
    have := hZ.mono
    have : Mono (hoPullback.map iX iY iZ ef eg) := by
      refine ⟨fun φ ψ h => hoPullback.hom_ext ?_ ?_ ?_⟩
      · refine (cancel_mono iX).1 ?_
        simpa using congrArg (· ≫ hoPullback.fst f g) h
      · refine (cancel_mono iY).1 ?_
        simpa using congrArg (· ≫ hoPullback.snd f g) h
      · refine (cancel_mono ((ihom (Δ[1] : SSet.{u})).map iZ)).1 ?_
        simpa using congrArg (· ≫ hoPullback.path f g) h
    exact fun l => (mono_iff_injective _).1 inferInstance
  mem_range := by
    intro m s v ⟨r, hr⟩
    have hvertex : ∀ {W W' : SSet.{u}} {iW : W' ⟶ W} (_ : IsComponentInclusion iW)
        (p : hoPullback f g ⟶ W) (p' : hoPullback f' g' ⟶ W'),
        hoPullback.map iX iY iZ ef eg ≫ p = p' ≫ iW → ∀ t : (Δ[m] : SSet.{u}) _⦋0⦌,
          (SSet.yonedaEquiv.symm s ≫ p).app (op ⦋0⦌) t ∈ Set.range (iW.app (op ⦋0⦌)) := by
      intro W W' iW hW p p' hp t
      obtain ⟨a, ha⟩ := hW.mem_range (p.app _ s) v ⟨p'.app _ r, by
        rw [← NatTrans.naturality_apply, ← hr]
        exact (congrArg (fun k : hoPullback f' g' ⟶ W => k.app (op ⦋0⦌) r) hp).symm⟩
      have hs : SSet.yonedaEquiv.symm s ≫ p = SSet.yonedaEquiv.symm a ≫ iW := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, ha]
      rw [hs]
      exact ⟨(SSet.yonedaEquiv.symm a).app _ t, rfl⟩
    obtain ⟨ψ, hψ⟩ := hX.exists_lift_hoPullback hY hZ ef eg (SSet.yonedaEquiv.symm s)
      (hvertex hX _ _ (hoPullback.map_fst ..)) (hvertex hY _ _ (hoPullback.map_snd ..))
    refine ⟨SSet.yonedaEquiv ψ, ?_⟩
    rw [← SSet.yonedaEquiv_comp, hψ, Equiv.apply_symm_apply]

/-- A map of cospans by component inclusions induces an isomorphism of homotopy fibre products
when the second inclusion is surjective on vertices and the first contains every vertex sent
into the components in the base. -/
theorem isIso_hoPullback_map (hX : IsComponentInclusion iX) (hY : IsComponentInclusion iY)
    (hZ : IsComponentInclusion iZ) (ef : f' ≫ iZ = iX ≫ f) (eg : g' ≫ iZ = iY ≫ g)
    (hY' : ∀ y : Y _⦋0⦌, y ∈ Set.range (iY.app (op ⦋0⦌)))
    (hcart : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x ∈ Set.range (iZ.app (op ⦋0⦌)) →
      x ∈ Set.range (iX.app (op ⦋0⦌))) : IsIso (hoPullback.map iX iY iZ ef eg) := by
  refine (hX.hoPullback_map hY hZ ef eg).isIso fun s => ?_
  have hs : ∀ {W : SSet.{u}} (k : hoPullback f g ⟶ W),
      SSet.yonedaEquiv.symm s ≫ k = SSet.const (k.app (op ⦋0⦌) s) := fun k => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨ed⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
    ⟨SSet.yonedaEquiv.symm s ≫ hoPullback.path f g,
      by rw [Category.assoc, ← hoPullback.condition₀]; exact hs _,
      by rw [Category.assoc, ← hoPullback.condition₁]; exact hs _⟩
  obtain ⟨b, hb⟩ := hY' ((hoPullback.snd f g).app _ s)
  obtain ⟨a, ha⟩ := hcart ((hoPullback.fst f g).app _ s)
    ((hZ.mem_range_of_π₀_eq (SSet.π₀.sound ed)).2 ⟨g'.app _ b,
      (congrArg (fun k : Y' ⟶ Z => k.app (op ⦋0⦌) b) eg).trans
        (congrArg (fun z => g.app _ z) hb)⟩)
  obtain ⟨ψ, hψ⟩ := hX.exists_lift_hoPullback hY hZ ef eg (SSet.yonedaEquiv.symm s)
    (fun t => ⟨a, by rw [hs, const_app_vertex, ha]⟩)
    (fun t => ⟨b, by rw [hs, const_app_vertex, hb]⟩)
  refine ⟨SSet.yonedaEquiv ψ, ?_⟩
  rw [← SSet.yonedaEquiv_comp, hψ, Equiv.apply_symm_apply]

end hoPullback

/-- A homotopy pullback square of Kan complexes restricts to a homotopy pullback square on
unions of components of its corners, provided the union in the initial corner consists of all
the components sent into the other two. -/
theorem isHomotopyPullback {W X Y Z W' X' Y' Z' : SSet.{u}}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    {iW : W' ⟶ W} {iX : X' ⟶ X} {iY : Y' ⟶ Y} {iZ : Z' ⟶ Z}
    [SSet.KanComplex W] [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    (hW : IsComponentInclusion iW) (hX : IsComponentInclusion iX)
    (hY : IsComponentInclusion iY) (hZ : IsComponentInclusion iZ)
    (ea : a' ≫ iX = iW ≫ a) (eb : b' ≫ iY = iW ≫ b) (ef : f' ≫ iZ = iX ≫ f)
    (eg : g' ≫ iZ = iY ≫ g)
    (hcart : ∀ w : W _⦋0⦌, a.app (op ⦋0⦌) w ∈ Set.range (iX.app (op ⦋0⦌)) →
      b.app (op ⦋0⦌) w ∈ Set.range (iY.app (op ⦋0⦌)) → w ∈ Set.range (iW.app (op ⦋0⦌)))
    (h : IsHomotopyPullback a b f g) : IsHomotopyPullback a' b' f' g' := by
  have := hX.kanComplex
  have := hY.kanComplex
  have := hZ.kanComplex
  have := hZ.mono
  have w' : a' ≫ f' = b' ≫ g' := (cancel_mono iZ).1 (by
    rw [Category.assoc, ef, ← Category.assoc, ea, Category.assoc, h.w, ← Category.assoc, ← eb,
      Category.assoc, ← eg, Category.assoc])
  have := kanComplex_hoPullback f g
  refine (isHomotopyPullback_iff w').2 (hW.isWeakEquivalence (hX.hoPullback_map hY hZ ef eg)
    (f := hoPullback.lift h.w) ?_ ?_ h.isWeakEquivalence_lift)
  · rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ ea eb
  · rintro w ⟨r, hr⟩
    refine hcart w ⟨(hoPullback.fst f' g').app _ r, ?_⟩ ⟨(hoPullback.snd f' g').app _ r, ?_⟩
    · refine ((congrArg (fun k : hoPullback f' g' ⟶ X => k.app (op ⦋0⦌) r)
        (hoPullback.map_fst ..)).symm.trans (congrArg (fun z => (hoPullback.fst f g).app _ z)
          hr)).trans ?_
      exact congrArg (fun k : W ⟶ X => k.app (op ⦋0⦌) w) (hoPullback.lift_fst h.w)
    · refine ((congrArg (fun k : hoPullback f' g' ⟶ Y => k.app (op ⦋0⦌) r)
        (hoPullback.map_snd ..)).symm.trans (congrArg (fun z => (hoPullback.snd f g).app _ z)
          hr)).trans ?_
      exact congrArg (fun k : W ⟶ Y => k.app (op ⦋0⦌) w) (hoPullback.lift_snd h.w)

/-- A product of component inclusions is a component inclusion. -/
theorem pi_map {ι : Type} {F F' : ι → SSet.{u}} {j : ∀ i, F' i ⟶ F i}
    (hj : ∀ i, IsComponentInclusion (j i)) : IsComponentInclusion (Limits.Pi.map j) where
  injective := by
    have := fun i => (hj i).mono
    exact fun l => (mono_iff_injective _).1 inferInstance
  mem_range := by
    intro m s v ⟨r, hr⟩
    have h : ∀ k, (Limits.Pi.π F k).app _ s ∈ Set.range ((j k).app (op ⦋m⦌)) := fun k =>
      (hj k).mem_range _ v ⟨(Limits.Pi.π F' k).app _ r, by
        rw [← NatTrans.naturality_apply, ← hr]
        exact (congrArg (fun q : (∏ᶜ F') ⟶ F k => q.app (op ⦋0⦌) r)
          (Limits.Pi.map_π j k)).symm⟩
    choose a ha using h
    refine ⟨SSet.yonedaEquiv (Limits.Pi.lift fun k => SSet.yonedaEquiv.symm (a k)), ?_⟩
    rw [← SSet.yonedaEquiv_comp, ← Equiv.eq_symm_apply]
    refine Limits.Pi.hom_ext _ _ fun k => SSet.yonedaEquiv.injective ?_
    rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π_assoc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ha]

/-- A weak homotopy equivalence from a Kan complex into a product of Kan complexes restricts to
one on unions of components, provided the union in the source consists of all the components
sent into those of every factor. -/
theorem isWeakEquivalence_pi_lift {ι : Type}
    {W W' : SSet.{u}} {F F' : ι → SSet.{u}} [SSet.KanComplex W] [∀ i, SSet.KanComplex (F i)]
    {φ : ∀ i, W ⟶ F i} {φ' : ∀ i, W' ⟶ F' i} {iW : W' ⟶ W} {j : ∀ i, F' i ⟶ F i}
    (hW : IsComponentInclusion iW) (hj : ∀ i, IsComponentInclusion (j i))
    (e : ∀ i, φ' i ≫ j i = iW ≫ φ i)
    (hcart : ∀ w : W _⦋0⦌, (∀ i, (φ i).app (op ⦋0⦌) w ∈ Set.range ((j i).app (op ⦋0⦌))) →
      w ∈ Set.range (iW.app (op ⦋0⦌)))
    (h : IsWeakEquivalence (Limits.Pi.lift φ)) : IsWeakEquivalence (Limits.Pi.lift φ') := by
  have := kanComplex_pi F
  refine hW.isWeakEquivalence (pi_map hj) (f := Limits.Pi.lift φ) ?_ ?_ h
  · exact Limits.Pi.hom_ext _ _ fun k => by simp [e]
  · rintro w ⟨r, hr⟩
    refine hcart w fun k => ⟨(Limits.Pi.π F' k).app _ r, ?_⟩
    refine ((congrArg (fun q : (∏ᶜ F') ⟶ F k => q.app (op ⦋0⦌) r)
      (Limits.Pi.map_π j k)).symm.trans (congrArg (fun z => (Limits.Pi.π F k).app _ z) hr)).trans ?_
    exact congrArg (fun q : W ⟶ F k => q.app (op ⦋0⦌) w) (Limits.Pi.lift_π φ k)

end IsComponentInclusion

/-- A map of simplicial spaces that is a component inclusion in levels `0` and `1` and contains
every arrow between two of its objects induces weak homotopy equivalences, in fact isomorphisms,
of spaces of arrows. -/
theorem isWeakEquivalence_mapSpace_map_of_componentInclusion
    {X X' : SimplicialObject SSet.{u}} (φ : X' ⟶ X)
    (h0 : IsComponentInclusion (φ.app (op ⦋0⦌))) (h1 : IsComponentInclusion (φ.app (op ⦋1⦌)))
    (hcart : ∀ e : (X _⦋1⦌) _⦋0⦌, edgeSource X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
      edgeTarget X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
      e ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)))
    (x y : (X' _⦋0⦌) _⦋0⦌) : IsWeakEquivalence (mapSpace.map φ x y) := by
  have : IsIso (mapSpace.map φ x y) :=
    h1.isIso_hoPullback_map (.of_isIso (𝟙 _)) (h0.tensorHom h0) _ _ (fun p => ⟨p, rfl⟩)
      fun e ⟨⟨a, b⟩, h⟩ => hcart e ⟨a, congrArg Prod.fst h⟩ ⟨b, congrArg Prod.snd h⟩
  exact isWeakEquivalence_of_isIso _

end CobordismLow.DualLink
