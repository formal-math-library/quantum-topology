import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitSide

/-!
# An atlas by regular retractions

For a smooth separated schematic map `f : V ⟶ X` with a section `s` and any `g : U ⟶ V`, `X` and
`U` smooth stacks with atlases by one affine, `U` has a finite atlas whose members are either the
side of `U` of a chart by a regular retraction or have empty base change to `X`.

## Main results

* `DerivedGeometry.Prestack.exists_chartAtlas`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X V U : Prestack k}

omit [CharZero k] in
/-- The side of `U` of two atlases receives every field-valued point after extending the field. -/
private theorem exists_unitSide_field_point (f : V ⟶ X) (g : U ⟶ V) [Quasicategory X.points]
    [Quasicategory U.points] (x₀ : DiscretePoint X.proj)
    (hx : ∀ y : DiscretePoint X.proj, IsField y.R → ∃ y' : DiscretePoint X.proj, IsField y'.R ∧
      Nonempty (SSet.Edge y.pt y'.pt) ∧ Nonempty (SSet.Edge x₀.pt y'.pt))
    (u₀ : DiscretePoint U.proj)
    (hu : ∀ y : DiscretePoint U.proj, IsField y.R → ∃ y' : DiscretePoint U.proj, IsField y'.R ∧
      Nonempty (SSet.Edge y.pt y'.pt) ∧ Nonempty (SSet.Edge u₀.pt y'.pt))
    (z : DiscretePoint U.proj) (hz : IsField z.R) :
    ∃ (b : DiscretePoint (unitSide.toPoints f g u₀.pt x₀.pt ≫ U.proj)), IsField b.R ∧
      Nonempty (SSet.Edge z.pt ((unitSide.toPoints f g u₀.pt x₀.pt).app _ b.pt)) := by
  have := animatedAlgebras.quasicategory k
  let G := Hom.points g ≫ Hom.points f
  have hG : G ≫ X.proj = U.proj := by simp only [G, Category.assoc, Hom.points_proj]
  obtain ⟨z₁, hz₁, ⟨d₁⟩, ⟨d₂⟩⟩ := hu z hz
  obtain ⟨y', hy', ⟨e₁⟩, ⟨e₂⟩⟩ := hx (z₁.map G hG) hz₁
  obtain ⟨z₂, hz₂, l, -, hl⟩ := DiscretePoint.exists_lift U.2 z₁
    (DiscretePoint.hom (x := z₁.map G hG) (y := y') e₁)
  let Z₂ : DiscretePoint U.proj := ⟨z₂, y'.R, hz₂⟩
  obtain ⟨w, -, -⟩ := DiscretePoint.exists_factor X.2 (x := z₁.map G hG) (y := y')
    (z := Z₂.map G hG) e₁ (l.map G) (φ := 𝟙 y'.R) ((Category.comp_id _).trans
      (hl.symm.trans (DiscretePoint.hom_map (x := z₁) (y := Z₂) l G hG).symm))
  obtain ⟨p₁, -⟩ := DiscretePoint.exists_comp U.2 (z := Z₂) d₁ l
  obtain ⟨p₂, -⟩ := DiscretePoint.exists_comp U.2 (z := Z₂) d₂ l
  obtain ⟨p₃, -⟩ := DiscretePoint.exists_comp X.2 (z := Z₂.map G hG) e₂ w
  obtain ⟨b₁, hb₁, -⟩ := exists_slicePointEdge_eq p₂
  obtain ⟨b₂, hb₂, -⟩ := exists_slicePointEdge_eq p₃
  refine ⟨⟨⟨(b₁, b₂), (congrArg (G.app _) hb₁).trans hb₂.symm⟩, y'.R,
    (congrArg (U.proj.app _) hb₁).trans hz₂⟩, hy', ⟨p₁.ofEq rfl hb₁.symm⟩⟩

/-- **An atlas by charts.**  `U` has a finite smooth atlas of which each member is the side of
`U` of a chart or has empty base change to `X`. -/
theorem exists_chartAtlas (hT : InfinityCat.IsEquivalence (toAnimated k)) (hX : IsSmoothStack X)
    (hU : IsSmoothStack U) {uX : PUnit.{u + 2} → X.points _⦋0⦌} (huX : IsSmoothAtlas X uX)
    {uU : PUnit.{u + 2} → U.points _⦋0⦌} (huU : IsSmoothAtlas U uU) {f : V ⟶ X}
    (hf : IsSmoothSchematic f) (hfsep : IsSeparatedMap f) {s : X ⟶ V}
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points)) (g : U ⟶ V) :
    ∃ (m : ℕ) (K : Fin m → KoszulChart f s g) (r : ℕ) (w : Fin r → DiscretePoint U.proj),
      (∀ j, IsSmoothPoint U (w j).pt) ∧
      (∀ j (d : (pointFibreProduct (Hom.points s) ((Hom.points g).app _ (w j).pt) :
          SSet.{u + 1}) _⦋0⦌),
        Subsingleton (pointRing (animatedAlgebras.piZero k) X.proj d.1.1)) ∧
      IsSmoothAtlas U fun i : ULift.{u + 1} (Fin m ⊕ Fin r) ↦
        Sum.elim (fun c ↦ (K c).w) (fun j ↦ (w j).pt) i.down := by
  classical
  have := animatedAlgebras.quasicategory k
  have : Quasicategory X.points := quasicategory_of_leftFibrations X.2
  have : Quasicategory U.points := quasicategory_of_leftFibrations U.2
  have : Quasicategory V.points := quasicategory_of_leftFibrations V.2
  obtain ⟨x₀, hx₀, hx⟩ := exists_discretePoint_atlas hX huX
  obtain ⟨u₀, hu₀, hu⟩ := exists_discretePoint_atlas hU huU
  obtain ⟨t, ht, hι⟩ := exists_discretePoint_section hs x₀
  obtain ⟨n, P, hP⟩ := exists_sectionPieces hT hX hf hfsep hs x₀ hx₀ ht hι
  obtain ⟨a, ha, has⟩ := exists_unitPoint f g u₀.pt x₀.pt hU hx₀ hu₀
  obtain ⟨e, he⟩ := Classical.skolem.1 fun q ↦
    exists_chart_or_empty (g := g) hT hU hfsep x₀ ht hι P hP ha has q
  obtain ⟨a', ha'⟩ := Classical.skolem.1 fun q ↦ (he q).2
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover
    (fun q : PrimeSpectrum a.R ↦ (PrimeSpectrum.basicOpen (e q) : Set (PrimeSpectrum a.R)))
    fun q ↦ (PrimeSpectrum.basicOpen (e q)).2.mem_nhds (he q).1
  let toU := unitSide.toPoints f g u₀.pt x₀.pt
  let C : PrimeSpectrum a.R → Prop := fun q ↦
    ∃ K : KoszulChart f s g, K.w = toU.app _ (a' q).pt
  let I₁ := {q : F // C q.1}
  let I₂ := {q : F // ¬ C q.1}
  refine ⟨Fintype.card I₁, fun c ↦ ((Fintype.equivFin I₁).symm c).2.choose, Fintype.card I₂,
    fun j ↦ (a' ((Fintype.equivFin I₂).symm j).1.1).map toU rfl, fun j ↦ ?_, fun j d ↦ ?_,
    fun i ↦ ?_, isJointlySurjective_of_fields U.2 fun z hz ↦ ?_⟩
  · obtain ⟨l, -, hs', -⟩ := ha' ((Fintype.equivFin I₂).symm j).1.1
    exact hs'
  · obtain ⟨l, -, -, hK | he'⟩ := ha' ((Fintype.equivFin I₂).symm j).1.1
    · exact absurd hK ((Fintype.equivFin I₂).symm j).2
    · exact he' d
  · obtain ⟨c | j⟩ := i
    · exact (((Fintype.equivFin I₁).symm c).2.choose).smooth_w
    · obtain ⟨l, -, hs', -⟩ := ha' ((Fintype.equivFin I₂).symm j).1.1
      exact hs'
  · obtain ⟨b, hb, ⟨ezb⟩⟩ := exists_unitSide_field_point f g x₀ hx u₀ hu z hz
    refine ⟨b.map toU rfl, hb, ⟨ezb⟩, ?_⟩
    obtain ⟨ξ⟩ := ha.nonempty_edge b.pt
    let := hb.toField
    have hq : (⟨RingHom.ker (DiscretePoint.hom ξ).hom.toRingHom, RingHom.ker_isPrime _⟩ :
        PrimeSpectrum a.R) ∈ (⊤ : Set (PrimeSpectrum a.R)) := trivial
    rw [← hF, Set.mem_iUnion₂] at hq
    obtain ⟨q, hqF, hq⟩ := hq
    obtain ⟨l, hl, -, -⟩ := ha' q
    obtain ⟨φ, hφ, -⟩ := hl.2 _ _ (isUnit_iff_ne_zero.2 fun h ↦ hq h :
      IsUnit ((DiscretePoint.hom ξ).hom (e q)))
    obtain ⟨w, -, -⟩ := DiscretePoint.exists_factor
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
        (unitSide.leftFibrations_toPoints f g u₀.pt x₀.pt) U.2) l ξ hφ
    by_cases hC : C q
    · let i : I₁ := ⟨⟨q, hqF⟩, hC⟩
      refine ⟨⟨Sum.inl (Fintype.equivFin I₁ i)⟩, ⟨(w.map toU).ofEq ?_ rfl⟩⟩
      simp only [Sum.elim_inl, Equiv.symm_apply_apply]
      exact hC.choose_spec.symm
    · let i : I₂ := ⟨⟨q, hqF⟩, hC⟩
      refine ⟨⟨Sum.inr (Fintype.equivFin I₂ i)⟩, ⟨(w.map toU).ofEq ?_ rfl⟩⟩
      simp only [Sum.elim_inr, Equiv.symm_apply_apply]
      rfl

end DerivedGeometry.Prestack
