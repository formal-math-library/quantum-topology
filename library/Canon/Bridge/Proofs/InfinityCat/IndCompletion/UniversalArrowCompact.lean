import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CompactColimit
import Canon.Lemmas.InfinityCat.AdjunctionRetract
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Compact objects along a universal arrow

Let `e : c ⟶ G d` be a universal arrow.  Composing with `e` maps the arrows out of `d` into the
values of a functor `q` to the arrows out of `c` into the values of `q ≫ G`; on each fibre this is
a comparison map, so it is a weak equivalence on every base change.  Hence `d` is compact when `c`
is and `G` keeps filtered colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.5.7.2.

## Main results

* `InfinityCat.exists_commaComparison`
* `InfinityCat.isCardinalCompact_of_isUniversalArrow`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet hiding Homotopy

namespace InfinityCat

variable {P S : SSet.{u}} [Quasicategory P] [Quasicategory S] {G : P ⟶ S}

omit [Quasicategory P] in
/-- The tautological family of a mapping space is the cylinder of its identity. -/
theorem mapSpaceEval_eq_homSpaceCylinder (a b : P _⦋0⦌) :
    mapSpaceEval P a b = (β_ _ _).hom ≫ homSpaceCylinder (𝟙 (homSpace P a b)) := by
  rw [homSpaceCylinder, Category.id_comp, MonoidalClosed.uncurry_eq,
    ← BraidedCategory.braiding_naturality_left_assoc]
  rfl

/-- Composition with a universal arrow `c ⟶ G d` compares the arrows out of `d` with those out
of `c`, by a weak equivalence over every base. -/
theorem exists_commaComparison {c : S _⦋0⦌} {d : P _⦋0⦌} {e : Edge c (G.app _ d)}
    (he : IsUniversalArrow G e) {W : SSet.{u}} {q : W ⟶ P} {q' : W ⟶ S} (hq : q ≫ G = q') :
    ∃ (Ψ : comma (SSet.const (X := (Δ[0] : SSet.{u})) d) q ⟶
        comma (SSet.const (X := (Δ[0] : SSet.{u})) c) q')
      (hΨ : Ψ ≫ comma.toProd _ q' ≫ snd _ _ = comma.toProd _ q ≫ snd _ _),
      ∀ {T : SSet.{u}} (ι : T ⟶ W), HigherCat.IsWeakEquivalence
        (pullback.map (comma.toProd _ q ≫ snd _ _) ι (comma.toProd _ q' ≫ snd _ _) ι Ψ (𝟙 _)
          (𝟙 _) ((Category.comp_id _).trans hΨ.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let A := comma (SSet.const (X := (Δ[0] : SSet.{u})) d) q
  let τ : A ⊗ Δ[1] ⟶ P := commaCylinder (𝟙 A)
  have τ₀ : ι₀ ≫ τ ≫ G = SSet.const (G.app _ d) := by
    rw [← Category.assoc, ι₀_commaCylinder]
    simp only [SSet.comp_const, SSet.const_comp]
  have τ₁ : ι₁ ≫ τ ≫ G = comma.toProd _ q ≫ snd _ _ ≫ q' := by
    rw [← Category.assoc, ι₁_commaCylinder, ← hq]
    simp only [Category.id_comp, Category.assoc]
  obtain ⟨h, h₀, h₁, hh⟩ := MapEdge.exists_cls_eq (edgeCls e A ≫ MapEdge.cls (τ ≫ G) τ₀ τ₁)
  obtain ⟨Ψ, hΨc, hΨe⟩ := exists_commaCylinder_eq
    (p := SSet.const (X := (Δ[0] : SSet.{u})) c) (q := q') (comma.toProd _ q) h
    (by rw [h₀]; simp only [SSet.comp_const]) h₁
  have hΨ : Ψ ≫ comma.toProd _ q' ≫ snd _ _ = comma.toProd _ q ≫ snd _ _ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) hΨe)
  refine ⟨Ψ, hΨ, fun {T} ι ↦ isWeakEquivalence_map_of_fibres
    (leftFibrations_comma_const_snd _ _) (leftFibrations_comma_const_snd _ _) Ψ hΨ ι fun b ↦ ?_⟩
  let v := ι.app _ b
  let y := q.app _ v
  have hy : q'.app _ v = G.app _ y := by rw [← hq]; rfl
  obtain ⟨J, hJ, hJk⟩ := exists_isPullback_homSpace_comma d q v (y := y) rfl
  obtain ⟨J', hJ', hJk'⟩ := exists_isPullback_homSpace_comma c q' v hy
  obtain ⟨φ, hφ, hφe⟩ := he y
  let M : SSet.{u} := SSet.mapSpace P d y
  let J₁ : M ⟶ A := J
  let J₁' : SSet.mapSpace S c (G.app _ y) ⟶
      comma (SSet.const (X := (Δ[0] : SSet.{u})) c) q' := J'
  have hJc : commaCylinder J₁ = mapSpaceEval P d y := by
    refine Eq.trans ?_ (mapSpaceEval_eq_homSpaceCylinder d y).symm
    exact (congrArg commaCylinder (Category.id_comp J).symm).trans (hJk (𝟙 _))
  have hJc' : commaCylinder J₁' = mapSpaceEval S c (G.app _ y) := by
    refine Eq.trans ?_ (mapSpaceEval_eq_homSpaceCylinder c (G.app _ y)).symm
    exact (congrArg commaCylinder (Category.id_comp J').symm).trans (hJk' (𝟙 _))
  have hJv : J₁ ≫ comma.toProd _ q ≫ snd _ _ = SSet.const v :=
    hJ.w.trans (SSet.comp_const _ _)
  have hJv' : J₁' ≫ comma.toProd _ q' ≫ snd _ _ = SSet.const v :=
    hJ'.w.trans (SSet.comp_const _ _)
  have hp : (J₁ ≫ Ψ) ≫ comma.toProd _ q' = (φ ≫ J₁') ≫ comma.toProd _ q' := by
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp only [Category.assoc]
    rw [hΨ, hJv, hJv', SSet.comp_const]
  have hs : ∀ f : M ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) c) q',
      ι₀ ≫ commaCylinder f = SSet.const c := fun f ↦ by
    rw [ι₀_commaCylinder]; simp only [SSet.comp_const]
  have ht : ι₁ ≫ commaCylinder (φ ≫ J₁') = SSet.const (G.app _ y) := by
    rw [ι₁_commaCylinder, Category.assoc, reassoc_of% hJv', SSet.const_comp, hy,
      SSet.comp_const]
  have ht' : ι₁ ≫ commaCylinder (J₁ ≫ Ψ) = SSet.const (G.app _ y) := by
    rw [ι₁_commaCylinder, Category.assoc, reassoc_of% hΨ, reassoc_of% hJv, SSet.const_comp, hy]
  have ec : commaCylinder (J₁ ≫ Ψ) = J₁ ▷ Δ[1] ≫ h := by rw [commaCylinder_comp, hΨc]
  have eτ : J₁ ▷ Δ[1] ≫ τ ≫ G = mapSpaceEval P d y ≫ G := by
    rw [← Category.assoc, ← commaCylinder_comp, Category.comp_id, hJc]
  have ee : J₁ ▷ Δ[1] ≫ snd A Δ[1] ≫ yonedaEquiv.symm e.edge =
      snd M Δ[1] ≫ yonedaEquiv.symm e.edge := by
    rw [whiskerRight_snd_assoc]
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1
    (MapEdge.cls_comp_precomp J₁ hh.symm)
  obtain ⟨σ', s₂', s₀', s₁'⟩ := hφ
  have hG₀ : ι₀ ≫ mapSpaceEval P d y ≫ G = SSet.const (G.app _ d) := by
    rw [← eτ, ι₀_comp_assoc, τ₀, SSet.comp_const]
  have hG₁ : ι₁ ≫ mapSpaceEval P d y ≫ G = SSet.const (G.app _ y) := by
    rw [← eτ, ι₁_comp_assoc, τ₁, reassoc_of% hJv, SSet.const_comp, hy]
  have hcls : MapEdge.cls (commaCylinder (J₁ ≫ Ψ)) (hs _) ht' =
      MapEdge.cls (commaCylinder (φ ≫ J₁')) (hs _) ht :=
    ((MapEdge.cls_comp_cls_iff _ _ _ (ι₀_snd_edge e M) (ι₁_snd_edge e M) hG₀ hG₁ _ _).2
      ⟨σ, s₂.trans ee, s₀.trans eτ, s₁.trans ec.symm⟩).symm.trans
      ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
        ⟨σ', s₂', s₀', s₁'.trans (by rw [commaCylinder_comp, hJc'])⟩)
  obtain ⟨H, H₀, H₁, Hp⟩ := MapEdge.exists_commaHomotopy (J₁ ≫ Ψ) (φ ≫ J₁') hp hcls
  have Hv : H ≫ comma.toProd _ q' ≫ snd _ _ =
      stdSimplex.isTerminalObj₀.from (M ⊗ Δ[1]) ≫ SSet.const v := by
    rw [reassoc_of% Hp, hΨ, hJv]
    simp only [SSet.comp_const]
  let H' : M ⊗ Δ[1] ⟶ SSet.mapSpace S c (G.app _ y) :=
    hJ'.lift H (stdSimplex.isTerminalObj₀.from _) Hv
  have hH' : H' ≫ J₁' = H := hJ'.lift_fst _ _ _
  refine ⟨_, _, J₁, J₁', ι₀ ≫ H', hJ, hJ', ?_, ?_⟩
  · have hend : ι₁ ≫ H' = φ := hJ'.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hH').trans H₁))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    obtain ⟨g, ⟨K₁⟩, ⟨K₂⟩⟩ := hφe
    have hw : HigherCat.IsWeakEquivalence φ := (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.of_homotopy_inverse _ g K₁ K₂)
    exact hw.of_homotopyClass_eq (homotopyClass_mk_eq H' rfl hend).symm
  · exact (H₀.symm.trans (congrArg (ι₀ ≫ ·) hH'.symm)).trans (Category.assoc _ _ _).symm

/-- If `e : c ⟶ G d` is a universal arrow, `c` is compact and `G` keeps filtered colimits, then
`d` is compact. -/
theorem isCardinalCompact_of_isUniversalArrow {κ : Cardinal.{w}} {c : S _⦋0⦌} {d : P _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) (hc : SSet.IsCardinalCompact.{w} κ c)
    (hG : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ P)
      (a : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K → SSet.IsColimitCocone a →
        MapsToColimit G a) :
    SSet.IsCardinalCompact.{w} κ d := by
  intro K hKs p a hK ha
  suffices key : ∀ (h : K ⊗ Δ[1] ⟶ P) (r : K ⟶ P) (a : (coconeSpace r) _⦋0⦌),
      coconeCylinder a = h → SSet.IsColimitCocone a →
      SSet.IsWeakEquivalence (pullback.fst (comma.toProd
        (SSet.const (X := (Δ[0] : SSet.{u})) d) (coconeHomotopy a))
        ((Δ[0] : SSet.{u}) ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) from
    key _ p a rfl ha
  intro h r a hah ha'
  obtain rfl : ι₀ ≫ h = r := by rw [← hah, ι₀_coconeCylinder]
  refine (isWeakEquivalence_legArrows_iff d h a hah).2 ?_
  have image : ∀ (g : K ⊗ Δ[1] ⟶ S) (s : K ⟶ S) (b : (coconeSpace s) _⦋0⦌),
      coconeCylinder b = g → SSet.IsColimitCocone b →
        HigherCat.IsWeakEquivalence (pullback.fst (legProj c g) ι₀) := by
    intro g s b hb hb'
    obtain rfl : ι₀ ≫ g = s := by rw [← hb, ι₀_coconeCylinder]
    exact (isWeakEquivalence_legArrows_iff c g b hb).1 (hc K hKs _ b hK hb')
  have hw : HigherCat.IsWeakEquivalence (pullback.fst (legProj c (h ≫ G)) ι₀) :=
    image _ _ _ (by rw [coconeCylinder_coconeSpaceMap, hah])
      ((mapsToColimit_iff G a).1 (hG K hKs _ a hK ha'))
  obtain ⟨Ψ, hΨ, hm⟩ := exists_commaComparison he (q := legMap h) (q' := legMap (h ≫ G))
    (Category.assoc _ _ _)
  have hΨw : HigherCat.IsWeakEquivalence Ψ := by
    have h₁ := hm (𝟙 (((Δ[0] : SSet.{u}) ⊗ K) ⊗ Δ[1]))
    refine (HigherCat.isWeakEquivalence_of_isIso (pullback.fst (legProj d h) (𝟙 _))).of_comp_left
      ?_
    convert h₁.comp (HigherCat.isWeakEquivalence_of_isIso
      (pullback.fst (legProj c (h ≫ G)) (𝟙 _))) using 1
    exact (pullback.lift_fst _ _ _).symm
  refine hΨw.of_comp_right ?_
  convert (hm ι₀).comp hw using 1
  exact (pullback.lift_fst _ _ _).symm

end InfinityCat
