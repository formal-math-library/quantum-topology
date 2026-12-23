import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.PointLocus
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductDatum
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionPullback
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.SectionEdge

/-!
# Charts compatible with a section

Let `h` be a homotopy over animated algebras from `s ≫ f` to the identity.  In a chart the
composite of `a`, the image of `e` and `h` has identity map, so it is invertible; after moving `e`
by the inverse, `a` and `e` form a pair of a section and the base change of `s` is unchanged.

## Main results

* `DerivedGeometry.Prestack.KoszulChart.exists_sectionPair`: the corrected edge.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X V U : Prestack k}

/-- The image of a point over a discrete algebra under a map of prestacks. -/
def imageDiscretePoint (φ : X ⟶ V) (x : DiscretePoint X.proj) : DiscretePoint V.proj :=
  x.map (Hom.points φ) (Hom.points_proj φ)

namespace KoszulChart

variable [Quasicategory X.points] [Quasicategory V.points] {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}
  {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points}

/-- **Correcting the edge of `s` of a chart.** -/
theorem exists_sectionPair (hh : h ≫ X.proj = fst _ _ ≫ X.proj) (K : KoszulChart f s g) :
    ∃ (e : Edge K.v ((Hom.points s).app _ K.x))
      (_ : V.proj.app _ e.edge = (discreteEdge K.eps).edge)
      (_ : ∃ q : (pointFibreProduct (Hom.points s) K.v : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial q ∧ q.1.1 = K.x ∧ (slicePointEdge q.1.2).edge = e.edge),
      IsSectionPair s f h₀ h₁ K.a e := by
  have := animatedAlgebras.quasicategory k
  let P : DiscretePoint X.proj := ⟨K.x, K.A, K.x_proj⟩
  let Q : DiscretePoint V.proj := ⟨K.v, K.B, K.v_proj⟩
  let P₁ := imageDiscretePoint f Q
  let P₂ := imageDiscretePoint f (imageDiscretePoint s P)
  have ha : DiscretePoint.hom (x := P) (y := P₁) K.a = K.sigma :=
    DiscretePoint.hom_eq_of_edge K.a_over
  have he : DiscretePoint.hom (x := Q) (y := imageDiscretePoint s P) K.e = K.eps :=
    DiscretePoint.hom_eq_of_edge K.e_over
  have hc : DiscretePoint.hom (x := P₂) (y := P) (component h h₀ h₁ K.x) = 𝟙 K.A := by
    refine DiscretePoint.hom_eq_of_edge (x := P₂) (y := P) ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hh, lift_fst_assoc, SSet.yonedaEquiv_comp]
    exact (congrArg (X.proj.app (op ⦋1⦌))
      (InfinityCat.const_app_edge _ (SSet.yonedaEquiv (𝟙 Δ[1])))).trans
        ((σ_naturality_apply _ _ _).trans
          ((congrArg _ K.x_proj).trans (discreteEdge_id_edge _).symm))
  obtain ⟨d₁, hd₁⟩ := TwoCells.exists_homMk_eq
    (homMk K.a.toTruncated ≫ homMk (K.e.map (Hom.points f)).toTruncated)
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (homMk d₁.toTruncated ≫ homMk (component h h₀ h₁ K.x).toTruncated)
  have hef : ∀ e : Edge K.v ((Hom.points s).app _ K.x),
      DiscretePoint.hom (x := P₁) (y := P₂) (e.map (Hom.points f)) =
        DiscretePoint.hom (x := Q) (y := imageDiscretePoint s P) e := fun e ↦
    DiscretePoint.hom_map (x := Q) (y := imageDiscretePoint s P) e _ _
  have hdm : DiscretePoint.hom (x := P) (y := P) d = 𝟙 K.A :=
    ((DiscretePoint.hom_eq_of_comp_eq (x := P) (y := P₂) (z := P) hd.symm).symm.trans
      (congrArg₂ (· ≫ ·) ((DiscretePoint.hom_eq_of_comp_eq (x := P) (y := P₁) (z := P₂)
        hd₁.symm).symm.trans ((congrArg₂ (· ≫ ·) ha ((hef K.e).trans he)).trans
          K.retraction.section_eps)) hc)).trans (Category.comp_id _)
  have : IsIso (DiscretePoint.hom (x := P) (y := P) d) := hdm ▸ inferInstance
  have hα : IsIso (homMk K.a.toTruncated ≫ homMk (K.e.map (Hom.points f)).toTruncated ≫
      homMk (component h h₀ h₁ K.x).toTruncated) := by
    rw [← Category.assoc]
    exact (hd.trans (congrArg (· ≫ _) hd₁)) ▸ (CoreKan.isInvertibleEdge_iff_isIso d).1
      (DiscretePoint.isInvertibleEdge (x := P) (y := P) X.2 d)
  obtain ⟨r, e₀, hr, he₀, hae₀⟩ :=
    InfinityCat.exists_section_correction (Hom.points s) (Hom.points f) h h₀ h₁ K.a K.e (hα := hα)
  have he₀m : DiscretePoint.hom (x := Q) (y := imageDiscretePoint s P) e₀ = K.eps := by
    have h₁' := DiscretePoint.hom_eq_of_comp_eq (x := Q) (y := imageDiscretePoint s P)
      (z := imageDiscretePoint s P) he₀.symm
    obtain ⟨d₁', hd₁'⟩ := TwoCells.exists_homMk_eq
      (homMk K.a.toTruncated ≫ homMk (e₀.map (Hom.points f)).toTruncated)
    have h₂ := DiscretePoint.hom_eq_of_comp_eq (x := P) (y := P₂) (z := P)
      (c := Edge.id P.pt) ((congrArg (· ≫ homMk (component h h₀ h₁ K.x).toTruncated) hd₁').trans
        ((Category.assoc _ _ _).trans
          (hae₀.trans (SSet.Truncated.HomotopyCategory.homMk_id _).symm)))
    have h₃ : K.sigma ≫ DiscretePoint.hom (x := Q) (y := imageDiscretePoint s P) e₀ = 𝟙 K.A :=
      (congrArg₂ (· ≫ ·) ha (hef e₀)).symm.trans
        ((DiscretePoint.hom_eq_of_comp_eq (x := P) (y := P₁) (z := P₂) hd₁'.symm).trans
          ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hc).symm.trans
            (h₂.trans (DiscretePoint.hom_id P)))))
    let R : K.A ⟶ K.A :=
      DiscretePoint.hom (x := imageDiscretePoint s P) (y := imageDiscretePoint s P) (r.map (Hom.points s))
    have h₄ : K.eps ≫ R = DiscretePoint.hom (x := Q) (y := imageDiscretePoint s P) e₀ :=
      (congrArg (· ≫ R) he).symm.trans h₁'
    have hR : R = 𝟙 K.A := (Category.id_comp R).symm.trans
      ((congrArg (· ≫ R) K.retraction.section_eps.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (K.sigma ≫ ·) h₄).trans h₃)))
    exact h₄.symm.trans ((congrArg (K.eps ≫ ·) hR).trans (Category.comp_id _))
  obtain ⟨e, he', hee⟩ := DiscretePoint.exists_edge_over_homMk (x := Q) (y := imageDiscretePoint s P) V.2 e₀
  rw [he₀m] at he'
  refine ⟨e, he', ?_, ?_⟩
  · obtain ⟨q, hq, hqx, hqe⟩ := K.exists_initial
    obtain ⟨D, hD, hDe⟩ := exists_slicePointEdge_eq e
    let q' : (pointFibreProduct (Hom.points s) K.v : SSet.{u + 1}) _⦋0⦌ := ⟨(K.x, D), hD.symm⟩
    have hr' : homMk (pointFibreProduct.pointArrow q).toTruncated ≫
        homMk ((r.ofEq hqx.symm rfl).map (Hom.points s)).toTruncated =
          homMk (pointFibreProduct.pointArrow q').toTruncated := by
      obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff K.e (r.map (Hom.points s)) e).2
        (he₀.symm.trans hee.symm)
      exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t.ofEq hqe.symm rfl hDe.symm⟩
    obtain ⟨G, hG⟩ := pointFibreProduct.exists_edge_over (c := q) (c' := q')
      (r.ofEq hqx.symm rfl) hr'
    have hl : leftFibrations ((pointFibreProduct (Hom.points s) K.v).ι ≫ fst _ _) :=
      leftFibrations_pointFibreProduct_fst _ _
    have := quasicategory_of_leftFibrations hl
    have hGi : InfinityCat.IsInvertibleEdge G := by
      refine (isInvertibleEdge_iff_edge G).2 (hl.isInvertibleEdge_of_map ?_)
      show X.points.IsInvertibleEdge G.edge.1.1
      rw [hG]
      exact (isInvertibleEdge_iff_edge r).1 ((CoreKan.isInvertibleEdge_iff_isIso r).2 hr)
    obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hGi
    exact ⟨q', hq.of_invStruct (I.ofEq rfl), rfl, hDe⟩
  · refine Eq.trans ?_ hae₀
    exact congrArg (fun z ↦ homMk K.a.toTruncated ≫ z ≫ _)
      (congrArg (SSet.Truncated.mapHomotopyCategory
        ((SSet.truncation 2).map (Hom.points f))).map hee)

end KoszulChart

end DerivedGeometry.Prestack
