import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AffineLocus
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionAlgebra

/-!
# One chart near the section

Let `τ : T ⟶ W` be a section of `ψ : W ⟶ Q` over an affine `Q`: `T` is corepresented by a point
`t` whose image in `Q` is initial as well.  Near each prime of `t` that `τ` sends into an affine
open with smooth algebra over `Q`, there is a basic open of that affine open such that the section
is cut out in it by a weakly regular sequence, compatibly with all the points and maps involved.

## Main results

* `DerivedGeometry.exists_sectionChart`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- Equal composites send an element to units together. -/
private theorem isUnit_apply_comp_congr {k : Type u} [CommRing k] {R A A' B : CommAlgCat.{u} k}
    (a : R ⟶ A) (f : A ⟶ B) (a' : R ⟶ A') (f' : A' ⟶ B) (h : a ≫ f = a' ≫ f') (v : R) :
    IsUnit (f'.hom (a'.hom v)) ↔ IsUnit (f.hom (a.hom v)) := by
  rw [show f'.hom (a'.hom v) = f.hom (a.hom v) from
    congrArg (fun F ↦ CommAlgCat.Hom.hom F v) h.symm]

/-- The map at the image of an edge is the map at the edge. -/
private theorem inv_pointMap_map_eq {k : Type u} [CommRing k] {P P' : SSet.{u + 1}}
    {p' : P' ⟶ animatedAlgebras k} (r : P ⟶ P') (x : DiscretePoint (r ≫ p')) {z : P _⦋0⦌}
    (e : Edge x.pt z) :
    x.ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) (r ≫ p') e =
      (x.map r rfl).ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) p' (e.map r) :=
  rfl

/-- An element is a unit along an edge exactly when it is one along its image. -/
private theorem isUnit_pointMap_map_iff_aux {k : Type u} [CommRing k] {P P' : SSet.{u + 1}}
    {p' : P' ⟶ animatedAlgebras k} (r : P ⟶ P') (x : DiscretePoint (r ≫ p')) {z : P _⦋0⦌}
    (e : Edge x.pt z) (v : x.R) (hr : r ≫ p' = r ≫ p') :
    IsUnit ((pointMap (animatedAlgebras.piZero k) p' (e.map r)).hom
        ((x.map r hr).ringIso.inv.hom v)) ↔
      IsUnit ((pointMap (animatedAlgebras.piZero k) (r ≫ p') e).hom (x.ringIso.inv.hom v)) :=
  @isUnit_apply_comp_congr k _ x.R
    (pointRing (animatedAlgebras.piZero k) (r ≫ p') x.pt)
    (pointRing (animatedAlgebras.piZero k) p' (r.app _ x.pt))
    (pointRing (animatedAlgebras.piZero k) p' (r.app _ z)) x.ringIso.inv
    (pointMap (animatedAlgebras.piZero k) (r ≫ p') e) (x.map r hr).ringIso.inv
    (pointMap (animatedAlgebras.piZero k) p' (e.map r)) (inv_pointMap_map_eq r x e) v

/-- An element is a unit along an edge when it is one along its image. -/
private theorem isUnit_pointMap_map_iff {k : Type u} [CommRing k] {P P' : SSet.{u + 1}}
    {p : P ⟶ animatedAlgebras k} {p' : P' ⟶ animatedAlgebras k} (r : P ⟶ P') (hr : r ≫ p' = p)
    (x : DiscretePoint p) {z : P _⦋0⦌} (e : Edge x.pt z) (v : x.R) :
    IsUnit ((pointMap (animatedAlgebras.piZero k) p' (e.map r)).hom
        ((x.map r hr).ringIso.inv.hom v)) ↔
      IsUnit ((pointMap (animatedAlgebras.piZero k) p e).hom (x.ringIso.inv.hom v)) := by
  subst hr
  exact isUnit_pointMap_map_iff_aux r x e v _

variable {k : Type u} [Field k] [CharZero k] {T W Q : SSet.{u + 1}}
  {pT : T ⟶ animatedAlgebras k} {pW : W ⟶ animatedAlgebras k} {pQ : Q ⟶ animatedAlgebras k}

/-- **The chart near a prime.**  The points `t'` and `v` corepresent a basic open of the section
and one of the affine open, the former being the part of `T` over the latter; the edges between
them lie over a regular retraction. -/
theorem exists_sectionChart (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hpT : leftFibrations pT) (hpW : leftFibrations pW) (hpQ : leftFibrations pQ)
    {τ : T ⟶ W} (hτ : τ ≫ pW = pT) {ψ : W ⟶ Q} (hψ : ψ ≫ pQ = pW)
    {t : DiscretePoint pT} (ht : IsStronglyInitial t.pt)
    (hι : IsStronglyInitial ((t.map τ hτ).map ψ hψ).pt) [Algebra.Smooth k t.R]
    {P : Set (W _⦋0⦌)} (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P)
    {c : DiscretePoint ((InfinityCat.fullSubcomplex W P).ι ≫ pW)} (hc : IsStronglyInitial c.pt)
    (e₀ : Edge ((t.map τ hτ).map ψ hψ).pt
      ((c.map (InfinityCat.fullSubcomplex W P).ι (p' := pW) rfl).map ψ hψ).pt)
    (he₀ : (DiscretePoint.hom e₀).hom.toRingHom.Smooth)
    (p : PrimeSpectrum t.R) {a : t.R} (hap : a ∉ p.asIdeal)
    (ha : ∀ (z : DiscretePoint pT) (e : Edge t.pt z.pt),
      IsUnit ((DiscretePoint.hom e).hom a) → τ.app _ z.pt ∈ P) :
    ∃ (t' : DiscretePoint pT) (v : DiscretePoint pW) (sigma : t'.R ⟶ v.R) (eps : v.R ⟶ t'.R)
      (l : Edge t.pt t'.pt) (a' : t.R) (r : c.R),
      Algebra.Smooth k t'.R ∧ Algebra.Smooth k v.R ∧ a' ∉ p.asIdeal ∧
        pT.app _ l.edge = (discreteEdge (DiscretePoint.hom l)).edge ∧
        InvertsUniversally (DiscretePoint.hom l) a' ∧
        (∀ z ∈ unitPoints (animatedAlgebras.piZero k) pT t.pt (t.ringIso.inv.hom a'),
          τ.app _ z ∈ elementOpen c r) ∧
        (∃ h, IsStronglyInitial
          (X := (InfinityCat.fullSubcomplex W (elementOpen c r) : SSet.{u + 1})) ⟨v.pt, h⟩) ∧
        (∃ h, IsStronglyInitial (X := (InfinityCat.fullSubcomplex T
          {z | τ.app _ z ∈ elementOpen c r} : SSet.{u + 1})) ⟨t'.pt, h⟩) ∧
        (∃ e : Edge ((t'.map τ hτ).map ψ hψ).pt (v.map ψ hψ).pt,
          pQ.app _ e.edge = (discreteEdge sigma).edge) ∧
        (∃ e : Edge v.pt (t'.map τ hτ).pt, pW.app _ e.edge = (discreteEdge eps).edge) ∧
        Nonempty (RegularRetraction sigma eps) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hpT
  have := quasicategory_of_leftFibrations hpW
  have := quasicategory_of_leftFibrations hpQ
  let pS := (InfinityCat.fullSubcomplex W P).ι ≫ pW
  have hpS : leftFibrations pS := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (InfinityCat.leftFibrations_fullSubcomplex_ι P hP) hpW
  have := quasicategory_of_leftFibrations hpS
  let ι : (InfinityCat.fullSubcomplex W P : SSet.{u + 1}) ⟶ W := (InfinityCat.fullSubcomplex W P).ι
  let σ₁ : t.R ⟶ c.R := DiscretePoint.hom e₀
  -- the retraction over the basic open of `a`
  have htoAway : InvertsUniversally (toAway a) a := InvertsUniversally.of_isLocalization _ a
    ((show (toAway a).hom.toRingHom.toAlgebra = (inferInstance : Algebra t.R (Localization.Away a))
      from Algebra.algebra_ext _ _ fun _ ↦ rfl) ▸ inferInstance)
  obtain ⟨zL, hzL, lL, -, hlL⟩ := DiscretePoint.exists_lift hpT t (toAway a)
  let tL : DiscretePoint pT := ⟨zL, _, hzL⟩
  have hlL' : DiscretePoint.hom (y := tL) lL = toAway a := hlL
  have hLP : (tL.map τ hτ).pt ∈ (InfinityCat.fullSubcomplex W P).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 (ha tL lL (hlL'.symm ▸ htoAway.1))
  let cW : DiscretePoint pW := c.map ι rfl
  obtain ⟨eL⟩ := hc.nonempty_edge ((tL.map τ hτ).toOpen hLP).pt
  let ε₀ : c.R ⟶ tL.R := DiscretePoint.hom (y := (tL.map τ hτ).toOpen hLP) eL
  have hε₀ : σ₁ ≫ ε₀ = toAway a := by
    let eW : Edge cW.pt (tL.map τ hτ).pt := eL.map ι
    have h₁ : DiscretePoint.hom (x := cW) (y := tL.map τ hτ) eW = ε₀ :=
      DiscretePoint.hom_map (y := (tL.map τ hτ).toOpen hLP) eL ι (p' := pW) rfl
    obtain ⟨e', he'⟩ := DiscretePoint.exists_comp hpQ (z := (tL.map τ hτ).map ψ hψ) e₀ (eW.map ψ)
    have h₂ : DiscretePoint.hom (x := (t.map τ hτ).map ψ hψ) (y := (tL.map τ hτ).map ψ hψ)
        ((lL.map τ).map ψ) = toAway a :=
      (DiscretePoint.hom_map (x := t.map τ hτ) (y := tL.map τ hτ) (lL.map τ) ψ hψ).trans
        ((DiscretePoint.hom_map (x := t) (y := tL) lL τ hτ).trans hlL')
    have h₃ : DiscretePoint.hom (x := cW.map ψ hψ) (y := (tL.map τ hτ).map ψ hψ) (eW.map ψ) = ε₀ :=
      (DiscretePoint.hom_map (x := cW) (y := tL.map τ hτ) eW ψ hψ).trans h₁
    exact ((congrArg (σ₁ ≫ ·) h₃.symm).trans he'.symm).trans
      ((DiscretePoint.hom_eq_of_isStronglyInitial hι e' _).trans h₂)
  obtain ⟨A, B, φ, ψB, sigma, eps, j, a', r, hA, hB, ha'p, hφ, hψB, hsq, heps, hj, hR⟩ :=
    exists_regularRetraction σ₁ he₀ a ε₀ hε₀ p hap
  -- the pushed points
  obtain ⟨zA, hzA, l, hl, hlhom⟩ := DiscretePoint.exists_lift hpT t φ
  let t' : DiscretePoint pT := ⟨zA, A, hzA⟩
  have hlhom' : DiscretePoint.hom (y := t') l = φ := hlhom
  obtain ⟨zB, hzB, m, hm, hmhom⟩ := DiscretePoint.exists_lift hpS c ψB
  let vS : DiscretePoint pS := ⟨zB, B, hzB⟩
  have hmhom' : DiscretePoint.hom (y := vS) m = ψB := hmhom
  let v : DiscretePoint pW := vS.map ι rfl
  have hav : IsUnit (φ.hom a) := by
    rw [← hj]
    exact htoAway.1.map j.hom
  have hAP : (t'.map τ hτ).pt ∈ (InfinityCat.fullSubcomplex W P).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 (ha t' l (hlhom'.symm ▸ hav))
  -- the edge over the retraction
  obtain ⟨w, hw, -⟩ := DiscretePoint.exists_factor hpT (y := tL) (z := t') lL l (φ := j)
    ((congrArg (· ≫ j) hlL').trans (hj.trans hlhom'.symm))
  let wS : Edge ((tL.map τ hτ).toOpen hLP).pt ((t'.map τ hτ).toOpen hAP).pt :=
    fullSubcomplexEdge (w.map τ)
  have hwS : DiscretePoint.hom wS = j := by
    rw [← DiscretePoint.hom_map wS ι (p' := pW) rfl]
    exact (DiscretePoint.hom_map (x := tL) (y := t') w τ hτ).trans
      (DiscretePoint.hom_eq_of_edge hw)
  obtain ⟨eA, heA⟩ := DiscretePoint.exists_comp hpS eL wS
  obtain ⟨eS, heS, -⟩ := DiscretePoint.exists_factor hpS (y := vS)
    (z := (t'.map τ hτ).toOpen hAP) m eA (φ := eps) (by
      rw [heA, hwS]
      exact (congrArg (· ≫ eps) hmhom').trans heps)
  obtain ⟨hvmem, hvi⟩ := exists_isStronglyInitial_elementOpen hT hpW hP hc (v := vS) m
    (φ := ψB) hm hψB
  obtain ⟨ht', ht'i⟩ := DiscretePoint.exists_isStronglyInitial_unitLocus hT hpT ht
    (y := t') l (φ := φ) hl hφ
  have hvO : v.pt ∈ elementOpen c r := (vertex_mem_fullSubcomplex_iff _).1 hvmem
  have htO : τ.app _ t'.pt ∈ elementOpen c r := elementOpen_closed hc hP _ _ (eS.map ι) hvO
  have hback : ∀ z ∈ unitPoints (animatedAlgebras.piZero k) pT t.pt (t.ringIso.inv.hom a'),
      τ.app _ z ∈ elementOpen c r := fun z hz ↦ by
    obtain ⟨ez⟩ := ht'i.nonempty_edge ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
    exact elementOpen_closed hc hP _ _ ((ez.map (InfinityCat.fullSubcomplex T _).ι).map τ) htO
  -- the map out of `ι` to `ψ v`
  obtain ⟨ev, hev⟩ := DiscretePoint.exists_comp hpQ (z := v.map ψ hψ) e₀ ((m.map ι).map ψ)
  replace hev : DiscretePoint.hom (y := v.map ψ hψ) ev = σ₁ ≫ ψB :=
    hev.trans (congrArg (σ₁ ≫ ·)
      ((DiscretePoint.hom_map (x := cW) (y := v) (m.map ι) ψ hψ).trans
        ((DiscretePoint.hom_map (y := vS) m ι (p' := pW) rfl).trans hmhom')))
  have hset : {z | τ.app _ z ∈ elementOpen c r} =
      unitPoints (animatedAlgebras.piZero k) pT t.pt (t.ringIso.inv.hom a') := by
    refine Set.Subset.antisymm (fun z hz lz ↦ ?_) hback
    obtain ⟨ez⟩ := hvi.nonempty_edge ⟨τ.app _ z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
    have hu : IsUnit ((DiscretePoint.hom ev).hom a') := by
      rw [hev, ← hsq]
      exact hφ.1.map sigma.hom
    let ezW : Edge (v.map ψ hψ).pt (ψ.app _ (τ.app _ z)) :=
      (ez.map (InfinityCat.fullSubcomplex W _).ι).map ψ
    obtain ⟨tc⟩ := hι.nonempty_compStruct ev ezW ((lz.map τ).map ψ)
    exact (isUnit_pointMap_map_iff τ hτ t lz a').1
      ((isUnit_pointMap_map_iff ψ hψ (t.map τ hτ) (lz.map τ) a').1
        (isUnit_pointMap_of_compStruct pQ tc ((DiscretePoint.isUnit_pointMap_iff ev a').2 hu)))
  obtain ⟨s, hs, -⟩ := DiscretePoint.exists_factor hpQ (x := (t.map τ hτ).map ψ hψ)
    (y := (t'.map τ hτ).map ψ hψ) (z := v.map ψ hψ) ((l.map τ).map ψ) ev (φ := sigma)
    ((congrArg (· ≫ sigma)
      ((DiscretePoint.hom_map (x := t.map τ hτ) (y := t'.map τ hτ) (l.map τ) ψ hψ).trans
        ((DiscretePoint.hom_map (y := t') l τ hτ).trans hlhom'))).trans (hsq.trans hev.symm))
  refine ⟨t', v, sigma, eps, l, a', r, hA, hB, ha'p, hlhom'.symm ▸ hl, hlhom'.symm ▸ hφ, hback,
    ⟨hvmem, hvi⟩, ?_, ⟨s, hs⟩, ⟨eS.map ι, heS⟩, hR⟩
  rw [hset]
  exact ⟨ht', ht'i⟩

end DerivedGeometry
