/-
The piece glued in at a corner of the closed model.
-/
import Canon.Lemmas.CassonGordon.Model.EndGluing
import Canon.Lemmas.CassonGordon.Model.EquivariantGluing
import Canon.Lemmas.CassonGordon.Model.InducedQuotient
import Canon.Lemmas.CassonGordon.Model.PolarBall

/-!
# Fillings of the ends

A filling is an oriented space with a free action of `G` and one end, equivariantly the cylinder
over the space induced from the sphere; it is a smooth manifold off a closed set with a
neighbourhood whose translates are disjoint, smoothly so along the end.

## Main definitions and results

* `CassonGordon.Filling`: a filling.
* `CassonGordon.Filling.sheetsEnd`, `CassonGordon.Filling.isCylinderEnd_sheetsEnd`: copies of it.
* `CassonGordon.Filling.exists_units_mapsOrientation`: the end has one sign against any
  orientation kept by `G`.
-/

open Set Function Topology Manifold AlgebraicTopology Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- An oriented piece with one end, the cylinder over the space induced from the sphere. -/
structure Filling {Γ G : Type} [CommGroup Γ] [CommGroup G] (φ : Γ →* G)
    (R : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) (Z N : Type)
    [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [MulAction G N] where
  /-- The orientation. -/
  orientation : singularChain Z 4 → Z → Prop
  /-- It is an orientation. -/
  isOrientation : IsOrientation orientation
  /-- The action keeps it. -/
  mapsOrientation_smul : ∀ (g : G) (f : C(Z, Z)), (∀ z, f z = g • z) →
    MapsOrientation f orientation orientation
  /-- The action is free. -/
  free : ∀ (g : G) (z : Z), g • z = z → g = 1
  /-- The end. -/
  cylinder : InducedQuotient φ (RotSphere R) × ℝ → Z
  /-- It is an end. -/
  isCylinderEnd : IsCylinderEnd cylinder
  /-- The end is equivariant. -/
  cylinder_smul : ∀ (g : G) (l : InducedQuotient φ (RotSphere R)) (t : ℝ),
    cylinder (g • l, t) = g • cylinder (l, t)
  /-- The smooth part. -/
  incl : N → Z
  /-- It is openly embedded. -/
  isOpenEmbedding_incl : IsOpenEmbedding incl
  /-- It is embedded equivariantly. -/
  incl_smul : ∀ (g : G) (y : N), incl (g • y) = g • incl y
  /-- The action on it is smooth. -/
  contMDiff_smul : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : N → N)
  /-- The neighbourhood of the rest. -/
  singularNhd : Set Z
  /-- It is open. -/
  isOpen_singularNhd : IsOpen singularNhd
  /-- Its translates are disjoint. -/
  eq_one_of_mem : ∀ g : G, ∀ z ∈ singularNhd, g • z ∈ singularNhd → g = 1
  /-- Its translates cover the rest. -/
  exists_smul_mem : ∀ z ∉ range incl, ∃ g : G, g • z ∈ singularNhd
  /-- The end in the smooth part, in the coordinates `e ^ t u`. -/
  endPoint : EuclideanSpace ℝ (Fin 4) → N
  /-- It is a local diffeomorphism off the origin. -/
  isLocalDiffeomorphAt_endPoint : ∀ v, v ≠ 0 →
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ endPoint v
  /-- It is the end. -/
  incl_endPoint : ∀ (u : RotSphere R) (t : ℝ),
    incl (endPoint (polarPoint (u, t))) = cylinder (inducedClass φ 1 u, t)

namespace Filling

variable {Γ G Z N : Type} [CommGroup Γ] [CommGroup G] {φ : Γ →* G}
  {R : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}
  [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [MulAction G N] (F : Filling φ R Z N)

/-- The end on a class. -/
theorem cylinder_class (g : G) (u : RotSphere R) (t : ℝ) :
    F.cylinder (inducedClass φ g u, t) = F.incl (g • F.endPoint (polarPoint (u, t))) := by
  rw [F.incl_smul, F.incl_endPoint, ← F.cylinder_smul, smul_inducedClass, mul_one]

/-- The end lies in the smooth part. -/
theorem cylinder_mem_range (p : InducedQuotient φ (RotSphere R) × ℝ) :
    F.cylinder p ∈ range F.incl := by
  obtain ⟨g, u, e⟩ := exists_inducedClass_eq p.1
  exact ⟨_, (F.cylinder_class g u p.2).symm.trans (by rw [e])⟩

/-- The ends of copies of the filling. -/
def sheetsEnd (ι : Type) (p : Sheets ι (InducedQuotient φ (RotSphere R)) × ℝ) : Sheets ι Z :=
  Sheets.mk (Sheets.index p.1) (F.cylinder (Sheets.proj p.1, p.2))

variable {ι : Type}

/-- The image of a set of times in the copies. -/
theorem mk_mem_sheetsEnd_iff (q : ι) (z : Z) (s : Set ℝ) :
    Sheets.mk q z ∈ F.sheetsEnd ι '' (univ ×ˢ s) ↔ z ∈ F.cylinder '' (univ ×ˢ s) := by
  constructor
  · rintro ⟨⟨l, t⟩, hp, e⟩
    exact ⟨(Sheets.proj l, t), ⟨trivial, hp.2⟩, congrArg Sheets.proj e⟩
  · rintro ⟨⟨l, t⟩, hp, rfl⟩
    exact ⟨(Sheets.mk q l, t), ⟨trivial, hp.2⟩, rfl⟩

/-- The copies of the end are openly embedded. -/
theorem isOpenEmbedding_sheetsEnd : IsOpenEmbedding (F.sheetsEnd ι) := by
  have hs : ∀ q : ι, IsOpenEmbedding (Prod.map (Sheets.mk q) id :
      InducedQuotient φ (RotSphere R) × ℝ → Sheets ι (InducedQuotient φ (RotSphere R)) × ℝ) :=
    fun q => (Sheets.isOpenEmbedding_mk q).prodMap IsOpenEmbedding.id
  have he : ∀ q : ι, IsOpenEmbedding fun p : InducedQuotient φ (RotSphere R) × ℝ =>
      Sheets.mk q (F.cylinder p) :=
    fun q => (Sheets.isOpenEmbedding_mk q).comp F.isCylinderEnd.isOpenEmbedding
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun ⟨l, t⟩ => ?_) ?_ fun S hS => ?_
  · exact ((hs (Sheets.index l)).continuousAt_iff
      (x := ((Sheets.proj l, t) : InducedQuotient φ (RotSphere R) × ℝ))).1
        (he _).continuous.continuousAt
  · rintro ⟨l, t⟩ ⟨l', t'⟩ e
    have h1 : Sheets.index l = Sheets.index l' := (congrArg Sheets.index e :)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1
      (F.isCylinderEnd.isOpenEmbedding.injective (congrArg Sheets.proj e :))
    refine Prod.ext ?_ h3
    rw [← Sheets.mk_index_proj l, ← Sheets.mk_index_proj l', h1]
    exact congrArg (Sheets.mk _) h2
  · have himg : F.sheetsEnd ι '' S = ⋃ q, (fun p => Sheets.mk q (F.cylinder p)) ''
        (Prod.map (Sheets.mk q) id ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨⟨l, t⟩, hp, rfl⟩
        exact mem_iUnion.2 ⟨Sheets.index l, (Sheets.proj l, t), hp, rfl⟩
      · intro hy
        obtain ⟨q, ⟨l, t⟩, hp, rfl⟩ := mem_iUnion.1 hy
        exact ⟨_, hp, rfl⟩
    rw [himg]
    exact isOpen_iUnion fun q => (he q).isOpenMap _ (hS.preimage (hs q).continuous)

/-- **The copies of the end are ends.** -/
theorem isCylinderEnd_sheetsEnd [Finite ι] : IsCylinderEnd (F.sheetsEnd ι) := by
  refine ⟨F.isOpenEmbedding_sheetsEnd, fun t => ?_, fun t => ?_⟩
  · have e : F.sheetsEnd ι '' (univ ×ˢ Ici t) =
        Sheets.proj ⁻¹' (F.cylinder '' (univ ×ˢ Ici t)) :=
      ext fun y => F.mk_mem_sheetsEnd_iff (Sheets.index y) (Sheets.proj y) (Ici t)
    rw [e]
    exact (F.isCylinderEnd.isClosed_tail t).preimage Sheets.continuous_proj
  · have e : (F.sheetsEnd ι '' (univ ×ˢ Ioi t))ᶜ =
        ⋃ q : ι, Sheets.mk q '' (F.cylinder '' (univ ×ˢ Ioi t))ᶜ := by
      refine ext fun y => ⟨fun hy => mem_iUnion.2 ⟨Sheets.index y, Sheets.proj y,
        fun h => hy ((F.mk_mem_sheetsEnd_iff (Sheets.index y) _ _).2 h), rfl⟩, fun hy => ?_⟩
      obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hy
      exact fun h => hz ((F.mk_mem_sheetsEnd_iff q z _).1 h)
    rw [e]
    exact isCompact_iUnion fun q => (F.isCylinderEnd.isCompact_core t).image
      (Sheets.isOpenEmbedding_mk q).continuous

/-- **The sign of the end.**  An orientation kept by `G` of a space containing the end agrees with
that of the filling up to one sign. -/
theorem exists_units_mapsOrientation [T2Space Z] [ContinuousConstSMul G Z] [Finite Γ] [Finite G]
    [T2Space (InducedQuotient φ (RotSphere R))] {A : Type} [TopologicalSpace A] [T2Space A]
    [MulAction G A] [ContinuousConstSMul G A] {O : singularChain A 4 → A → Prop}
    (hO : IsOrientation O)
    (hkeep : ∀ g : G, MapsOrientation ((Homeomorph.smul g : A ≃ₜ A) : C(A, A)) O O)
    {a : C(InducedQuotient φ (RotSphere R) × ℝ, A)} (ha : IsOpenEmbedding a)
    (heq : ∀ (g : G) l t, a (g • l, t) = g • a (l, t)) :
    ∃ u : ℤˣ, MapsOrientation ⟨F.cylinder, F.isCylinderEnd.isOpenEmbedding.continuous⟩
      (pullbackOrientation a O) (signedOrientation u F.orientation) := by
  let b : C(InducedQuotient φ (RotSphere R) × ℝ, Z) :=
    ⟨F.cylinder, F.isCylinderEnd.isOpenEmbedding.continuous⟩
  have : Nonempty (InducedQuotient φ (RotSphere R)) :=
    ⟨inducedClass φ 1 (Classical.arbitrary _)⟩
  refine exists_units_agree (by norm_num) hO F.isOrientation ha
    (b := b) F.isCylinderEnd.isOpenEmbedding
    (S := Prod.map (inducedClass φ 1) id '' (univ ×ˢ univ))
    ((RotSphere.isPreconnected_univ.prod isPreconnected_univ).image _
      ((inducedClass φ 1).continuous.prodMap continuous_id).continuousOn) fun p => ?_
  obtain ⟨g, u, e⟩ := exists_inducedClass_eq p.1
  let f : InducedQuotient φ (RotSphere R) × ℝ ≃ₜ InducedQuotient φ (RotSphere R) × ℝ :=
    (Homeomorph.smul g⁻¹).prodCongr (Homeomorph.refl ℝ)
  refine ⟨f, ⟨(u, p.2), ⟨trivial, trivial⟩, Prod.ext ?_ rfl⟩, ?_, ?_⟩
  · show inducedClass φ 1 u = g⁻¹ • p.1
    rw [← e, smul_inducedClass, inv_mul_cancel]
  · exact mapsOrientation_pullbackOrientation_of_commute f.injective f.isOpenMap
      (gA := ((Homeomorph.smul g⁻¹ : A ≃ₜ A) : C(A, A))) (Homeomorph.smul g⁻¹).injective
      (fun q => heq g⁻¹ q.1 q.2) (hkeep g⁻¹)
  · exact mapsOrientation_pullbackOrientation_of_commute f.injective f.isOpenMap
      (gA := ((Homeomorph.smul g⁻¹ : Z ≃ₜ Z) : C(Z, Z))) (Homeomorph.smul g⁻¹).injective
      (fun q => F.cylinder_smul g⁻¹ q.1 q.2) (F.mapsOrientation_smul g⁻¹ _ fun _ => rfl)

end Filling

end CassonGordon
