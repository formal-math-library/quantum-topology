import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionPullback
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SliceDiscretePoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AffineLocus

/-!
# The fibre of a section over a point of an affine open

An affine open `O` of the base change of `f` to an affine is corepresented by a point `v`.  When
the part of the section over `O` is corepresented by a point `t'` that receives from `v` an edge
over a split surjection, the base change of the section to the affine of the point of `v` is
corepresented by the point of `t'` with that edge.

## Main results

* `DerivedGeometry.Prestack.exists_isStronglyInitial_section_fibre`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Transporting the ends of an edge keeps its map. -/
private theorem hom_ofEq {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k} {x y : DiscretePoint p}
    {a b : P _⦋0⦌} (ha : p.app _ a = discreteVertex x.R) (hb : p.app _ b = discreteVertex y.R)
    (e : SSet.Edge x.pt y.pt) (hx : x.pt = a) (hy : y.pt = b) :
    DiscretePoint.hom (x := ⟨a, x.R, ha⟩) (y := ⟨b, y.R, hb⟩) (e.ofEq hx hy) =
      DiscretePoint.hom e := by
  subst hx hy
  exact congrArg DiscretePoint.hom (SSet.Edge.ext rfl)

variable {X V : Prestack k} [Quasicategory X.points]
  [Quasicategory V.points] (f : V ⟶ X) (s : X ⟶ V) (x₀ : X.points _⦋0⦌)

/-- The map to the base change of `f` induced by `s`. -/
abbrev pullbackSection : (pointFibreProduct (Hom.points (s ≫ f)) x₀ : SSet.{u + 1}) ⟶
    (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) :=
  pointFibreProductMap (Hom.points s) (Hom.points f) x₀

variable {f s x₀}

omit [Quasicategory X.points] [Quasicategory V.points] in
/-- The point of `V` under the image of a point of the section. -/
theorem fst_pullbackSection (z : (pointFibreProduct (Hom.points (s ≫ f)) x₀ : SSet.{u + 1}) _⦋0⦌) :
    ((pullbackSection f s x₀).app _ z).1.1 = (Hom.points s).app _ z.1.1 :=
  have h := fun w ↦ ConcreteCategory.congr_hom
    (NatTrans.congr_app (pointFibreProductMap_fst (Hom.points s) (Hom.points f) x₀) (op ⦋0⦌)) w
  h z

/-- **The fibre of the section.** -/
theorem exists_isStronglyInitial_section_fibre
    {O : Set ((pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) _⦋0⦌)}
    (hO : ∀ a b, SSet.Edge a b → a ∈ O → b ∈ O) {v : DiscretePoint (baseChangeProj f x₀)}
    (hvmem : v.pt ∈ (InfinityCat.fullSubcomplex
      (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) O).obj (op ⦋0⦌))
    (hv : IsStronglyInitial (X := (InfinityCat.fullSubcomplex
      (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) O : SSet.{u + 1})) ⟨v.pt, hvmem⟩)
    {t' : DiscretePoint (baseChangeProj (s ≫ f) x₀)}
    (htmem : t'.pt ∈ (InfinityCat.fullSubcomplex
      (pointFibreProduct (Hom.points (s ≫ f)) x₀ : SSet.{u + 1})
      {z | (pullbackSection f s x₀).app _ z ∈ O}).obj (op ⦋0⦌))
    (ht' : IsStronglyInitial (X := (InfinityCat.fullSubcomplex
      (pointFibreProduct (Hom.points (s ≫ f)) x₀ : SSet.{u + 1})
      {z | (pullbackSection f s x₀).app _ z ∈ O} : SSet.{u + 1})) ⟨t'.pt, htmem⟩)
    {sigma : t'.R ⟶ v.R} {eps : v.R ⟶ t'.R} (hsec : sigma ≫ eps = 𝟙 t'.R)
    (e : SSet.Edge v.pt ((pullbackSection f s x₀).app _ t'.pt))
    (he : (baseChangeProj f x₀).app _ e.edge = (discreteEdge eps).edge) :
    ∃ c : (pointFibreProduct (Hom.points s) v.pt.1.1 : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial c ∧ c.1.1 = t'.pt.1.1 ∧ (slicePointEdge c.1.2).edge = e.edge.1.1 := by
  have := animatedAlgebras.quasicategory k
  let W := (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1})
  let τ := pullbackSection f s x₀
  let fW := (pointFibreProduct (Hom.points f) x₀).ι ≫ fst _ _
  let π := (InfinityCat.fullSubcomplex W O).ι ≫ fW
  have hπ : leftFibrations π := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (InfinityCat.leftFibrations_fullSubcomplex_ι O hO) (leftFibrations_pointFibreProduct_fst _ _)
  let vV : DiscretePoint V.proj := ⟨v.pt.1.1, v.R, v.over⟩
  let σV := altSlice.forget (SSet.const vV.pt : Δ[0] ⟶ V.points)
  have hσV : leftFibrations σV := altSlice.leftFibrations_forget _
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := V.points) vV.pt
  obtain ⟨G, hG, hGv⟩ := hσV.exists_map_of_isStronglyInitial π hv (identityPoint vV.pt)
    (SSet.yonedaEquiv_const vV.pt)
  have hGinit : IsStronglyInitial (G.app _ ⟨v.pt, hvmem⟩) := hGv ▸ hid
  have heq := leftFibrations.isEquivalence_pullback_map hπ hσV G hG hv hGinit (Hom.points s)
  -- the part of the section over `O` is the base change
  obtain ⟨τ', -, sq⟩ := InfinityCat.exists_isPullback_fullSubcomplex_preimage τ O
  have sq' := sq.flip.paste_vert (isPullback_pointFibreProductMap (Hom.points s) (Hom.points f) x₀)
  let α := sq'.isoIsPullback _ _ (IsPullback.of_hasPullback π (Hom.points s))
  let β := (IsPullback.of_hasPullback σV (Hom.points s)).flip.isoIsPullback _ _
    (isPullback_fibreProduct (Hom.points s) σV)
  let z₀ : (InfinityCat.fullSubcomplex (pointFibreProduct (Hom.points (s ≫ f)) x₀ : SSet.{u + 1})
      {z | τ.app _ z ∈ O} : SSet.{u + 1}) _⦋0⦌ := ⟨t'.pt, htmem⟩
  let G' := Limits.pullback.lift (Limits.pullback.fst π (Hom.points s) ≫ G)
    (Limits.pullback.snd π (Hom.points s))
    (by rw [Category.assoc, hG, Limits.pullback.condition]) ≫ β.hom
  let c₀ : (pointFibreProduct (Hom.points s) vV.pt : SSet.{u + 1}) _⦋0⦌ :=
    G'.app _ (α.hom.app _ z₀)
  have hc₀ : IsStronglyInitial c₀ :=
    (InfinityCat.isStronglyInitial_app_iff_of_isIso β.hom _).2
      (heq.isStronglyInitial_app
        ((InfinityCat.isStronglyInitial_app_iff_of_isIso α.hom _).2 ht'))
  have hx : c₀.1.1 = t'.pt.1.1 := by
    have h : α.hom ≫ G' ≫ (DerivedGeometry.fibreProduct (Hom.points s) σV).ι ≫ fst _ _ =
        (InfinityCat.fullSubcomplex _ _).ι ≫
          (pointFibreProduct (Hom.points (s ≫ f)) x₀).ι ≫ fst _ _ := by
      simp only [G', β, α, Category.assoc, IsPullback.isoIsPullback_hom_fst,
        Limits.pullback.lift_snd, IsPullback.isoIsPullback_hom_snd]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z₀
  have hq : c₀.1.2 = G.app _ (τ'.app _ z₀) := by
    have h : α.hom ≫ G' ≫ (DerivedGeometry.fibreProduct (Hom.points s) σV).ι ≫ snd _ _ = τ' ≫ G := by
      simp only [G', β, α, Category.assoc, IsPullback.isoIsPullback_hom_snd,
        Limits.pullback.lift_fst, IsPullback.isoIsPullback_hom_fst_assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z₀
  have hτ' : (τ'.app _ z₀).1 = τ.app _ t'.pt := by
    have h := fun w ↦ ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) w
    exact (h z₀).symm
  -- the edge of the point found is over the retraction
  let pP := baseChangeProj s vV.pt
  have hP : leftFibrations pP := leftFibrations_baseChangeProj s vV.pt
  have := quasicategory_of_leftFibrations hP
  have hxover : pP.app _ c₀ = discreteVertex t'.R := (congrArg (X.proj.app _) hx).trans t'.over
  let C₀ : DiscretePoint pP := ⟨c₀, t'.R, hxover⟩
  have hψ := baseChangeProj_eq s vV.pt
  let ψ := (pointFibreProduct (Hom.points s) vV.pt).ι ≫ snd _ _
  have : Quasicategory (InfinityCat.fullSubcomplex W O : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations hπ
  let τt : DiscretePoint ((InfinityCat.fullSubcomplex W O).ι ≫ baseChangeProj f x₀) :=
    ⟨τ'.app _ z₀, t'.R, (congrArg ((baseChangeProj f x₀).app _) hτ').trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (pointFibreProductMap_baseChangeProj f s x₀) (op ⦋0⦌)) _).trans t'.over)⟩
  let vS : DiscretePoint ((InfinityCat.fullSubcomplex W O).ι ≫ baseChangeProj f x₀) :=
    ⟨⟨v.pt, hvmem⟩, v.R, v.over⟩
  obtain ⟨d⟩ := hv.nonempty_edge τt.pt
  have hd : DiscretePoint.hom (x := vS) (y := τt) d = eps := by
    let e' : SSet.Edge vS.pt τt.pt :=
      InfinityCat.fullSubcomplexEdge (e.ofEq rfl hτ'.symm)
    exact (DiscretePoint.hom_eq_of_isStronglyInitial (x := vS) hv d e').trans
      (DiscretePoint.hom_eq_of_edge (x := vS) (y := τt) (e := e') (φ := eps) he)
  let Q₀ : DiscretePoint (σV ≫ V.proj) := C₀.map ψ hψ
  have homQ : ∀ ω : SSet.Edge (DiscretePoint.identity vV).pt Q₀.pt,
      DiscretePoint.hom (x := DiscretePoint.identity vV) (y := Q₀) ω = eps := by
    intro ω
    have hGp : G ≫ σV ≫ V.proj = (InfinityCat.fullSubcomplex W O).ι ≫ baseChangeProj f x₀ := by
      rw [← Category.assoc, hG]
      rfl
    let dG : SSet.Edge (DiscretePoint.identity vV).pt Q₀.pt := (d.map G).ofEq hGv hq.symm
    refine (DiscretePoint.hom_eq_of_isStronglyInitial (x := DiscretePoint.identity vV) hid ω dG).trans
      (Eq.trans ?_ hd)
    exact (hom_ofEq (x := vS.map G hGp) (y := τt.map G hGp) (DiscretePoint.identity vV).over
      Q₀.over (d.map G) hGv hq.symm).trans
      (DiscretePoint.hom_map (x := vS) (y := τt) d G hGp)
  -- move to the given edge
  let eV : SSet.Edge vV.pt ((Hom.points s).app _ t'.pt.1.1) :=
    (e.map fW).ofEq rfl (fst_pullbackSection t'.pt)
  have heV : V.proj.app _ eV.edge = (discreteEdge eps).edge := he
  let y : DiscretePoint V.proj := ⟨(Hom.points s).app _ t'.pt.1.1, t'.R,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj s) (op ⦋0⦌)) _).trans t'.over⟩
  obtain ⟨q, hqy, hqe⟩ := exists_slicePointEdge_eq eV
  let C₁ : DiscretePoint pP := ⟨⟨(t'.pt.1.1, q), hqy.symm⟩, t'.R, t'.over⟩
  let Q₁ : DiscretePoint (σV ≫ V.proj) := C₁.map ψ hψ
  obtain ⟨χ⟩ := hc₀.nonempty_edge C₁.pt
  obtain ⟨ω₀⟩ := hid.nonempty_edge Q₀.pt
  obtain ⟨ω₁⟩ := hid.nonempty_edge Q₁.pt
  have hQ₁ : DiscretePoint.hom (x := DiscretePoint.identity vV) (y := Q₁) ω₁ = eps :=
    (DiscretePoint.hom_slicePointEdge vV Q₁ ω₁).symm.trans
      (DiscretePoint.hom_eq_of_edge (x := vV) (y := Q₁.map σV rfl) (φ := eps)
        ((congrArg (V.proj.app _) hqe).trans heV))
  have hχ : DiscretePoint.hom (x := C₀) (y := C₁) χ = 𝟙 t'.R := by
    have : Quasicategory (altSlice (SSet.const vV.pt : Δ[0] ⟶ V.points)) :=
      quasicategory_of_leftFibrations hσV
    obtain ⟨t⟩ := hid.nonempty_compStruct ω₀ (χ.map ψ) ω₁
    have h := DiscretePoint.hom_comp (x := DiscretePoint.identity vV) (y := Q₀) (z := Q₁) t
    rw [homQ ω₀, hQ₁] at h
    have h' : eps ≫ DiscretePoint.hom (x := C₀) (y := C₁) χ = eps :=
      (congrArg (eps ≫ ·) (DiscretePoint.hom_map (x := C₀) (y := C₁) χ ψ hψ).symm).trans h
    calc DiscretePoint.hom (x := C₀) (y := C₁) χ
        = sigma ≫ eps ≫ DiscretePoint.hom (x := C₀) (y := C₁) χ := by
          rw [← Category.assoc, hsec, Category.id_comp]
      _ = 𝟙 t'.R := by rw [h', hsec]
  have : IsIso (DiscretePoint.hom (x := C₀) (y := C₁) χ) := by rw [hχ]; exact IsIso.id _
  exact ⟨C₁.pt, DiscretePoint.isStronglyInitial hP (x := C₀) (y := C₁) hc₀ χ, rfl, hqe⟩

end DerivedGeometry.Prestack
