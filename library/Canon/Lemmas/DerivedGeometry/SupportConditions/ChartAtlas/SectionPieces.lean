import Canon.DerivedGeometry.SchematicMap
import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.KoszulChart
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.OpenSmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionChart
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionFibre
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward

/-!
# Pieces of the base change of `f` around its section

Over the affine of a smooth point of a smooth stack `X`, a smooth schematic map `f : V ⟶ X` with
a section has finitely many affine opens that cover the section, on each of which the section is
cut out by a regular sequence and gives the data of a chart except for the point of `U`.

## Main results

* `DerivedGeometry.Prestack.SectionPiece`: one such open with its data.
* `DerivedGeometry.Prestack.exists_sectionPieces`: finitely many cover the section.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry

/-- An isomorphism followed by a smooth map is smooth. -/
private theorem smooth_isIso_comp {k : Type u} [CommRing k] {R A B : CommAlgCat.{u} k} (a : R ⟶ A)
    [IsIso a] (m : A ⟶ B) (hm : m.hom.toRingHom.Smooth) : (a ≫ m).hom.toRingHom.Smooth :=
  (RingHom.Smooth.of_bijective (f := a.hom.toRingHom)
    (ConcreteCategory.bijective_of_isIso a)).comp hm

/-- An element with nonzero image in the residue field of a prime avoids it. -/
private theorem notMem_of_apply_ne_zero {k : Type u} [CommRing k] {R : CommAlgCat.{u} k}
    (p : PrimeSpectrum R) {K : CommAlgCat.{u} k} {f g : R ⟶ K} (hfg : f = g)
    (hg : RingHom.ker g.hom = p.asIdeal) {a : R} (h : f.hom a ≠ 0) : a ∉ p.asIdeal := fun ha ↦ by
  subst hfg
  exact h (RingHom.mem_ker.1 (hg.symm ▸ ha))

/-- Equal maps send an element to units together. -/
private theorem isUnit_congr_hom {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} {f g : A ⟶ B}
    (e : f = g) {r : A} (h : IsUnit (g.hom r)) : IsUnit (f.hom r) :=
  e ▸ h

namespace DiscretePoint

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- An edge over a degenerate one has identity map. -/
theorem hom_eq_id {x : DiscretePoint p} {b : P _⦋0⦌} (hb : p.app _ b = discreteVertex x.R)
    (e : Edge x.pt b) (he : p.app _ e.edge = (animatedAlgebras k : SSet.{u + 1}).σ 0
      (p.app _ x.pt)) : hom (y := ⟨b, x.R, hb⟩) e = 𝟙 x.R := by
  refine hom_eq_of_edge (he.trans ?_)
  rw [x.over]
  exact (congrArg Edge.edge ((congrArg (fun e ↦ e.map (animatedAlgebras.ofAlgebraFunctor k))
    (nerve.edgeMk_id x.R)).trans (Edge.map_id _ _))).symm

/-- Edges between initial points have invertible maps. -/
theorem isIso_hom_of_isStronglyInitial (hp : leftFibrations p) {x y : DiscretePoint p}
    (hx : IsStronglyInitial x.pt) (hy : IsStronglyInitial y.pt) (e : Edge x.pt y.pt) :
    IsIso (hom e) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨e'⟩ := hy.nonempty_edge x.pt
  obtain ⟨c, hc⟩ := exists_comp hp e e'
  obtain ⟨c', hc'⟩ := exists_comp hp e' e
  rw [hom_eq_of_isStronglyInitial hx c (Edge.id _), hom_id] at hc
  rw [hom_eq_of_isStronglyInitial hy c' (Edge.id _), hom_id] at hc'
  exact ⟨hom e', hc.symm, hc'.symm⟩

/-- Smoothness of the map of an edge out of an initial point does not depend on that point. -/
theorem smooth_hom_of_isStronglyInitial (hp : leftFibrations p) {x y z : DiscretePoint p}
    (hx : IsStronglyInitial x.pt) (hy : IsStronglyInitial y.pt)
    (h : ∀ e : Edge y.pt z.pt, (hom e).hom.toRingHom.Smooth) (e : Edge x.pt z.pt) :
    (hom e).hom.toRingHom.Smooth := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨ω⟩ := hx.nonempty_edge y.pt
  obtain ⟨ω'⟩ := hy.nonempty_edge z.pt
  obtain ⟨e', he'⟩ := exists_comp hp ω ω'
  have := isIso_hom_of_isStronglyInitial hp hx hy ω
  rw [hom_eq_of_isStronglyInitial hx e e', he']
  exact smooth_isIso_comp (hom ω) (hom ω') (h ω')

end DiscretePoint

namespace Prestack

variable {k : Type u} [Field k] [CharZero k] {X V : Prestack k}

/-- An affine open of the base change of `f` to the affine of a point, on which the section is cut
out by a regular retraction, with the resulting points and edges of a chart. -/
structure SectionPiece (f : V ⟶ X) (s : X ⟶ V) (x₀ : X.points _⦋0⦌) where
  /-- the open -/
  opens : Set ((pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) _⦋0⦌)
  closed : ∀ a b, SSet.Edge a b → a ∈ opens → b ∈ opens
  /-- its point -/
  v : DiscretePoint (baseChangeProj f x₀)
  v_mem : v.pt ∈ (InfinityCat.fullSubcomplex
    (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) opens).obj (op ⦋0⦌)
  v_initial : IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) opens : SSet.{u + 1})) ⟨v.pt, v_mem⟩
  exists_apply_ne_zero : ∀ (ω z : DiscretePoint (baseChangeProj f x₀))
    (ez : SSet.Edge ω.pt z.pt), IsField z.R → z.pt ∈ opens →
      ∃ e : ω.R, (DiscretePoint.hom ez).hom e ≠ 0 ∧
        ∀ (y : DiscretePoint (baseChangeProj f x₀)) (ey : SSet.Edge ω.pt y.pt),
          IsUnit ((DiscretePoint.hom ey).hom e) → y.pt ∈ opens
  smooth_v : IsSmoothPoint V v.pt.1.1
  /-- the algebra of the point of `X` -/
  A : CommAlgCat.{u} k
  smooth_A : Algebra.Smooth k A
  smooth_B : Algebra.Smooth k v.R
  /-- the map of `f` -/
  sigma : A ⟶ v.R
  /-- the map of `s` -/
  eps : v.R ⟶ A
  /-- the regular sequence -/
  retraction : RegularRetraction sigma eps
  /-- the point of `X` -/
  x : X.points _⦋0⦌
  x_proj : X.proj.app _ x = discreteVertex A
  smooth_x : IsSmoothPoint X x
  /-- the edge of `f` -/
  a : SSet.Edge x ((Hom.points f).app _ v.pt.1.1)
  /-- the edge of `s` -/
  e : SSet.Edge v.pt.1.1 ((Hom.points s).app _ x)
  a_over : X.proj.app _ a.edge = (discreteEdge sigma).edge
  e_over : V.proj.app _ e.edge = (discreteEdge eps).edge
  exists_initial : ∃ q : (pointFibreProduct (Hom.points s) v.pt.1.1 : SSet.{u + 1}) _⦋0⦌,
    IsStronglyInitial q ∧ q.1.1 = x ∧ (slicePointEdge q.1.2).edge = e.edge

variable [Quasicategory X.points] [Quasicategory V.points] {f : V ⟶ X} {s : X ⟶ V}

omit [CharZero k] [Quasicategory V.points] in
/-- An affine open of the base change with smooth algebra is corepresented by a point over a
discrete algebra that is smooth over that of `x₀`. -/
theorem exists_discretePoint_smooth (x₀ : DiscretePoint X.proj)
    {P : Set ((pointFibreProduct (Hom.points f) x₀.pt : SSet.{u + 1}) _⦋0⦌)}
    (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
    {c₁ : (InfinityCat.fullSubcomplex
      (pointFibreProduct (Hom.points f) x₀.pt : SSet.{u + 1}) P : SSet.{u + 1}) _⦋0⦌}
    (hc₁ : IsStronglyInitial c₁)
    (hs₁ : animatedAlgebras.IsSmooth (X.proj.app _ (pointFibreProduct.edge c₁.1))) :
    ∃ c : DiscretePoint ((InfinityCat.fullSubcomplex
        (pointFibreProduct (Hom.points f) x₀.pt : SSet.{u + 1}) P).ι ≫ baseChangeProj f x₀.pt),
      IsStronglyInitial c.pt ∧ ∀ e : SSet.Edge (DiscretePoint.identity x₀).pt
        ((c.map (InfinityCat.fullSubcomplex _ P).ι (p' := baseChangeProj f x₀.pt) rfl).map
          ((pointFibreProduct (Hom.points f) x₀.pt).ι ≫ snd _ _) (baseChangeProj_eq f x₀.pt)).pt,
        (DiscretePoint.hom e).hom.toRingHom.Smooth := by
  have := animatedAlgebras.quasicategory k
  let σ := altSlice.forget (SSet.const x₀.pt : Δ[0] ⟶ X.points)
  let ψ := (pointFibreProduct (Hom.points f) x₀.pt).ι ≫ snd _ _
  let ι := (InfinityCat.fullSubcomplex
    (pointFibreProduct (Hom.points f) x₀.pt : SSet.{u + 1}) P).ι
  have hψ := baseChangeProj_eq f x₀.pt
  have hW := leftFibrations_baseChangeProj f x₀.pt
  have hS : leftFibrations (ι ≫ baseChangeProj f x₀.pt) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι P hP) hW
  have := quasicategory_of_leftFibrations hS
  let spe := slicePointEdge (ψ.app _ c₁.1)
  have hsm : animatedAlgebras.IsSmooth (spe.map X.proj).edge := hs₁
  have htr : animatedAlgebras.IsTruncated 0 ((ι ≫ baseChangeProj f x₀.pt).app _ c₁) :=
    isTruncated_of_isFlat ((spe.map X.proj).ofEq x₀.over
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ (op ⦋0⦌)) c₁.1)) hsm.1
      (isTruncated_discreteVertex x₀.R)
  obtain ⟨c, j, hj⟩ := exists_discretePoint_of_isTruncated hS c₁ htr
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hj
  refine ⟨c, hc₁.of_invStruct (I.ofEq rfl), fun e ↦ ?_⟩
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge ((j.map ι).map ψ)
  rw [← DiscretePoint.hom_slicePointEdge x₀ _ e]
  refine DiscretePoint.smooth_hom _ ?_
  have hinv : InfinityCat.IsInvertibleEdge (forgetEdge ((j.map ι).map ψ)) :=
    ((hj.map ι).map ψ).map σ
  have h : animatedAlgebras.IsSmooth ((slicePointEdge (ψ.app _ (ι.app _ c.pt))).map X.proj).edge :=
    animatedAlgebras.IsSmooth.comp (t.map X.proj) hsm
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (hinv.map X.proj))
  exact h

omit [CharZero k] [Quasicategory V.points] in
/-- A point of `X` has an edge to its image under `s ≫ f` over the identity. -/
theorem exists_edge_section
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (x : DiscretePoint X.proj) :
    ∃ e : SSet.Edge x.pt ((Hom.points (s ≫ f)).app _ x.pt),
      DiscretePoint.hom (y := x.map (Hom.points (s ≫ f)) (Hom.points_proj _)) e = 𝟙 x.R := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨h, h₀, h₁, hq, hh⟩ := hs.exists_invertibleTransformation
  let y := x.map (Hom.points (s ≫ f)) (Hom.points_proj _)
  let κ := SSet.Edge.mk' (X := X.points)
    (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const x.pt) (𝟙 Δ[1]) ≫ h))
  let κ' : SSet.Edge y.pt x.pt := κ.ofEq ((δ_one_component h _).trans (by rw [h₀]; rfl))
    ((δ_zero_component h _).trans (by rw [h₁]; rfl))
  have hκ : DiscretePoint.hom (x := y) (y := x) κ' = 𝟙 x.R :=
    DiscretePoint.hom_eq_id (x := y) x.over κ' (app_component_eq hq x.pt)
  obtain ⟨g, -, hg⟩ := exists_inverse_edge (isInvertibleEdge_of_edge_eq (f := κ) rfl (hh x.pt) :
    InfinityCat.IsInvertibleEdge κ')
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff κ' g (SSet.Edge.id y.pt)).2
    (hg.trans (SSet.Truncated.HomotopyCategory.homMk_id _).symm)
  have h := DiscretePoint.hom_comp (x := y) (y := x) (z := y) t
  rw [hκ, DiscretePoint.hom_id] at h
  exact ⟨g, (Category.id_comp _).symm.trans h⟩

/-- **A piece near a prime** of the point of the section. -/
theorem exists_sectionPiece (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hX : IsSmoothStack X) (hf : IsSmoothSchematic f) (hfsep : IsSeparatedMap f)
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (x₀ : DiscretePoint X.proj) (hx₀ : IsSmoothPoint X x₀.pt)
    {t : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt)} (ht : IsStronglyInitial t.pt)
    (hι : IsStronglyInitial
      (((pointFibreProduct (Hom.points (s ≫ f)) x₀.pt).ι ≫ snd _ _).app _ t.pt)) (p : PrimeSpectrum t.R) :
    ∃ (K : SectionPiece f s x₀.pt) (a' : t.R),
      a' ∉ p.asIdeal ∧ ∀ z : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt),
        ∀ e : SSet.Edge t.pt z.pt, IsUnit ((DiscretePoint.hom e).hom a') →
          (pullbackSection f s x₀.pt).app _ z.pt ∈ K.opens := by
  have := animatedAlgebras.quasicategory k
  let W := (pointFibreProduct (Hom.points f) x₀.pt : SSet.{u + 1})
  let τ := pullbackSection f s x₀.pt
  let ψ : W ⟶ altSlice (SSet.const x₀.pt : Δ[0] ⟶ X.points) :=
    (pointFibreProduct (Hom.points f) x₀.pt).ι ≫ snd _ _
  have hτ := pointFibreProductMap_baseChangeProj f s x₀.pt
  have hψ := baseChangeProj_eq f x₀.pt
  have hpW := leftFibrations_baseChangeProj f x₀.pt
  have hpT := leftFibrations_baseChangeProj (s ≫ f) x₀.pt
  have hpQ : leftFibrations (altSlice.forget (SSet.const x₀.pt : Δ[0] ⟶ X.points) ≫ X.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (altSlice.leftFibrations_forget _) X.2
  have := quasicategory_of_leftFibrations hpT
  have := quasicategory_of_leftFibrations hpQ
  let fT := (pointFibreProduct (Hom.points (s ≫ f)) x₀.pt).ι ≫ fst _ _
  have hfT : leftFibrations fT := leftFibrations_pointFibreProduct_fst _ _
  have hιw : IsStronglyInitial ((t.map τ hτ).map ψ hψ).pt := by
    have h := fun w ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
      (pointFibreProductMap_snd (Hom.points s) (Hom.points f) x₀.pt) (op ⦋0⦌)) w
    exact ((h t.pt).symm ▸ hι :)
  have hxt : IsSmoothPoint X (fT.app _ t.pt) :=
    isSmoothPoint_of_isPullback (Hom.points (s ≫ f)) (Hom.points_proj _) hx₀
      (isPullback_fibreProduct (Hom.points (s ≫ f)) _).flip ht
  have hsm : Algebra.Smooth k t.R := DiscretePoint.algebra_smooth hX (t.map fT rfl) hxt
  obtain ⟨-, n, P, hP, hcov⟩ := hf.2 x₀.pt
  obtain ⟨zκ, hzκ, lκ, -, hlκ⟩ := DiscretePoint.exists_lift hpT t
    (S := CommAlgCat.of k p.asIdeal.ResidueField)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k t.R p.asIdeal.ResidueField))
  let Z : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt) := ⟨zκ, _, hzκ⟩
  have hκf : IsField (CommAlgCat.of k p.asIdeal.ResidueField) :=
    Field.toIsField p.asIdeal.ResidueField
  obtain ⟨i, hi⟩ := hcov (Z.map τ hτ).pt
    ((CommAlgCat.algEquivOfIso (Z.map τ hτ).ringIso).toMulEquiv.isField hκf)
  obtain ⟨hopen, c₁, hc₁, hs₁⟩ := hP i
  have hPi : ∀ a b, SSet.Edge a b → a ∈ P i → b ∈ P i := fun a b e ha ↦ by
    obtain ⟨O, hO⟩ := hopen a
    refine (hO b e).2 fun q _ ↦ (hO a (SSet.Edge.id a)).1 ha ⟨q, ?_⟩
    rw [show pointMap (animatedAlgebras.piZero k) (baseChangeProj f x₀.pt) (SSet.Edge.id a) = 𝟙 _
      from (congrArg nerve.homEquiv (SSet.Edge.map_id _ _)).trans (nerve.homEquiv_id _)]
    rfl
  obtain ⟨c, hc, hcs⟩ := exists_discretePoint_smooth x₀ hPi hc₁ hs₁
  obtain ⟨e₀⟩ := hιw.nonempty_edge
    ((c.map (InfinityCat.fullSubcomplex W (P i)).ι (p' := baseChangeProj f x₀.pt) rfl).map ψ hψ).pt
  have he₀ : (DiscretePoint.hom e₀).hom.toRingHom.Smooth :=
    DiscretePoint.smooth_hom_of_isStronglyInitial hpQ hιw
      (InfinityCat.HomInitial.isStronglyInitial_identity (X := X.points) x₀.pt) hcs e₀
  obtain ⟨a, haz, ha⟩ := exists_apply_ne_zero_of_mem_open (ω := t.map τ hτ) hopen
    (z := Z.map τ hτ) (lκ.map τ) hκf hi
  have hκhom : DiscretePoint.hom (x := t.map τ hτ) (y := Z.map τ hτ) (lκ.map τ) =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k t.R p.asIdeal.ResidueField) :=
    (DiscretePoint.hom_map (x := t) (y := Z) lκ τ hτ).trans hlκ
  have hker : RingHom.ker (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k t.R p.asIdeal.ResidueField)).hom = p.asIdeal :=
    Ideal.ext fun _ ↦ Ideal.algebraMap_residueField_eq_zero
  have hap : a ∉ p.asIdeal := notMem_of_apply_ne_zero p hκhom hker haz
  have ha' : ∀ (z : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt)) (e : SSet.Edge t.pt z.pt),
      IsUnit ((DiscretePoint.hom e).hom a) → τ.app _ z.pt ∈ P i := fun z e h ↦
    ha (z.map τ hτ) (e.map τ) (isUnit_congr_hom (DiscretePoint.hom_map (x := t) (y := z) e τ hτ) h)
  obtain ⟨t', v, sigma, eps, l, a', r, hA, hB, ha'p, hl, hinv, hback, ⟨hvm, hvi⟩, ⟨htm, hti⟩,
    ⟨sQ, hsQ⟩, ⟨eW, heW⟩, ⟨R⟩⟩ := exists_sectionChart hT hpT hpW hpQ hτ hψ ht hιw hPi hc e₀
      he₀ p hap ha'
  have hclosed := elementOpen_closed (r := r) hc hPi
  let x : DiscretePoint X.proj := t'.map fT rfl
  obtain ⟨q, hq, hqx, hqe⟩ :=
    exists_isStronglyInitial_section_fibre hclosed hvm hvi htm hti R.section_eps eW heW
  let eV : SSet.Edge v.pt.1.1 ((Hom.points s).app _ x.pt) :=
    (eW.map ((pointFibreProduct (Hom.points f) x₀.pt).ι ≫ fst _ _)).ofEq rfl
      (fst_pullbackSection t'.pt)
  let fv : DiscretePoint X.proj := ⟨(Hom.points f).app _ v.pt.1.1, v.R,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj f) (op ⦋0⦌)) _).trans
      v.over⟩
  let mid : DiscretePoint X.proj := x.map (Hom.points (s ≫ f)) (Hom.points_proj _)
  have hsrc : (altSlice.forget (SSet.const x₀.pt : Δ[0] ⟶ X.points)).app _
      (ψ.app _ (τ.app _ t'.pt)) = mid.pt :=
    (τ.app _ t'.pt).2.symm.trans (congrArg ((Hom.points f).app _) (fst_pullbackSection t'.pt))
  let sX : SSet.Edge mid.pt fv.pt := (sQ.map (altSlice.forget _)).ofEq hsrc v.pt.2.symm
  have hsX : DiscretePoint.hom (x := mid) (y := fv) sX = sigma :=
    DiscretePoint.hom_eq_of_edge (x := mid) (y := fv) (φ := sigma) hsQ
  obtain ⟨κ, hκ⟩ := exists_edge_section hs x
  obtain ⟨a₁, ha₁⟩ := DiscretePoint.exists_comp X.2 (x := x) (y := mid) (z := fv) κ sX
  rw [hκ, hsX] at ha₁
  obtain ⟨aX, haX, -⟩ := DiscretePoint.exists_edge_over X.2 (x := x) (y := fv) a₁
  rw [ha₁.trans (Category.id_comp sigma)] at haX
  have hco := DiscretePoint.isCoCartesianEdge_piZero hT (p := baseChangeProj (s ≫ f) x₀.pt)
    hl hinv
  have hiu := DiscretePoint.invertsUniversally_pointMap l hinv
  have hsx : IsSmoothPoint X x.pt := isSmoothPoint_localisation hT hfT ht hxt l hco hiu
  have hcover : ∀ (z : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt)) (e : SSet.Edge t.pt z.pt),
      IsUnit ((DiscretePoint.hom e).hom a') → τ.app _ z.pt ∈ elementOpen c r :=
    fun z e h ↦ hback z.pt ((DiscretePoint.mem_unitLocus_iff (z := z) ht e a').2 h)
  have hsv : IsSmoothPoint V v.pt.1.1 :=
    isSmoothPoint_elementOpen hT hfsep hx₀ hopen hPi hc (w := v.pt) (hw := hvm) hvi
  exact ⟨{ opens := elementOpen c r, closed := hclosed, v := v, v_mem := hvm, v_initial := hvi,
           exists_apply_ne_zero := fun ω z ez hz hmem ↦
             exists_apply_ne_zero_of_mem_elementOpen hpW hopen hPi hc ez hz hmem
           smooth_v := hsv
           A := t'.R, smooth_A := hA, smooth_B := hB, sigma := sigma, eps := eps
           retraction := R, x := x.pt, x_proj := x.over
           smooth_x := hsx
           a := aX, e := eV, a_over := haX, e_over := heW
           exists_initial := ⟨q, hq, hqx, hqe⟩ }, a', ha'p, hcover⟩

/-- **Pieces cover the section.**  Finitely many pieces contain the images of the field-valued
points of the section. -/
theorem exists_sectionPieces (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hX : IsSmoothStack X) (hf : IsSmoothSchematic f) (hfsep : IsSeparatedMap f)
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (x₀ : DiscretePoint X.proj) (hx₀ : IsSmoothPoint X x₀.pt)
    {t : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt)} (ht : IsStronglyInitial t.pt)
    (hι : IsStronglyInitial
      (((pointFibreProduct (Hom.points (s ≫ f)) x₀.pt).ι ≫ snd _ _).app _ t.pt)) :
    ∃ (m : ℕ) (K : Fin m → SectionPiece f s x₀.pt),
      ∀ z : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt), IsField z.R →
        ∃ i, (pullbackSection f s x₀.pt).app _ z.pt ∈ (K i).opens := by
  have key := fun p ↦ exists_sectionPiece hT hX hf hfsep hs x₀ hx₀ ht hι p
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (leftFibrations_baseChangeProj (s ≫ f) x₀.pt)
  obtain ⟨K, hKa⟩ := Classical.skolem.1 key
  obtain ⟨a', ha'⟩ := Classical.skolem.1 hKa
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover
    (fun p : PrimeSpectrum t.R ↦ (PrimeSpectrum.basicOpen (a' p) : Set (PrimeSpectrum t.R)))
    fun p ↦ (PrimeSpectrum.basicOpen (a' p)).2.mem_nhds (ha' p).1
  refine ⟨F.card, fun i ↦ K (F.equivFin.symm i).1, fun z hz ↦ ?_⟩
  let := hz.toField
  obtain ⟨e⟩ := ht.nonempty_edge z.pt
  have hq : (⟨RingHom.ker (DiscretePoint.hom e).hom.toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum t.R) ∈ (⊤ : Set (PrimeSpectrum t.R)) := trivial
  rw [← hF, Set.mem_iUnion₂] at hq
  obtain ⟨p, hp, hmem⟩ := hq
  refine ⟨F.equivFin ⟨p, hp⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact (ha' p).2 z e (isUnit_iff_ne_zero.2 fun h ↦ hmem h)

end Prestack

end DerivedGeometry
