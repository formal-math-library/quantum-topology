/-
Tangential structures of families of oriented bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.CubeFrames
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.OrientedKind
import Canon.Lemmas.Bordism.Higher.StructureExtension
import Canon.Lemmas.CobordismProgram.StrictLifts.Walls
import Canon.Lemmas.Topology.VectorBundleSum

/-!
# Structures for a universal orientation

A bundle of rank `n` with a continuous family of orientations of the fibres is universal when its
frames of each sign form a weakly contractible space.  Then a structure for the bundle is no more
than an orientation: over a cube, a family of oriented bordisms has a structure that extends one
given on the boundary, and so every family of oriented bordisms over a simplex has a structure that
extends one given over the faces.

## Main definitions

* `HigherBord.IsUniversalOrientation ω`: the orientation `ω` of a bundle is universal.

## Main results

* `HigherBord.hasCubeLifts_structurePoint`: structures over cubes.
* `HigherBord.exists_extend_of_mem_structureSpace`: structures extend from the faces.
-/

open Bundle Module Set Topology Filter CobordismProgram.BaseChange

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]

/-- **The faces of a family of bordisms are walls.** -/
theorem PBordSimplex.hasWalls (σ : PBordSimplex r n d k l) :
    HasWalls {x : σ.M | ∃ i, x.1.2.2.1 i = 0} := fun x => by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x.1.2.2.1 j ≠ 0 := by
    by_contra! h
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ => h i).symm.trans x.1.2.2.2)
  obtain ⟨m, W, O, e, p, hW, hxW, hO, he, hp, hNW, hpO, hei, hpi⟩ :=
    (σ.submersion x x.2).exists_chart j
  choose q hqM hq using hpO
  have hτ : Continuous fun y : σ.M => y.1.toAmbient :=
    Total.continuous_toAmbient.comp continuous_subtype_val
  refine ⟨l + m, range (Fin.castAdd m), {y | y.1.2.2.1 j ≠ 0} ∩ (fun y => y.1.toAmbient) ⁻¹' W, O,
    fun y => e y.1.toAmbient, fun z => if hz : z ∈ O then ⟨q z hz, hqM z hz⟩ else x, ?_, ⟨hj, hxW⟩,
      hO, he.comp hτ.continuousOn fun y hy => hy.2, ?_, ?_, ?_⟩
  · exact (isOpen_ne_fun ((continuous_apply j).comp (continuous_subtype_val.comp (by fun_prop)))
      continuous_const).inter (hW.preimage hτ)
  · refine (Total.isInducing_toAmbient.comp .subtypeVal).continuousOn_iff.2
      (hp.congr fun z hz => ?_)
    simp only [Function.comp_apply, dif_pos hz]
    exact hq z hz
  · rintro y ⟨hyj, hyW⟩
    obtain ⟨hyO, hpy⟩ := hNW _ ⟨⟨_, y.2, rfl⟩, hyW⟩
    refine ⟨hyO, (dif_pos hyO).trans (Subtype.ext (Total.toAmbient_injective
      ((hq _ hyO).trans hpy))), fun ⟨i, hi⟩ => ?_⟩
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := j) (by rintro rfl; exact hyj hi)
    exact ⟨_, ⟨i', rfl⟩, (hei _ _).trans hi⟩
  · rintro z hz ⟨_, ⟨i, rfl⟩, hi⟩
    refine ⟨j.succAbove i, ?_⟩
    simp only [dif_pos hz]
    exact (congrFun (congrArg (fun y : Ambient r d l => y.2.2) (hq z hz)) _).trans
      ((hpi z hz i).trans hi)

/-- The tuples of vectors of one fibre with the sign `s`. -/
def signTuples (ω : ∀ x, (Fin n → E x) → SignType) (s : SignType) :
    Set (X × (Fin n → TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :=
  {p | ∃ e : Fin n → E p.1, ω p.1 e = s ∧ ∀ i, p.2 i = ⟨p.1, e i⟩}

/-- A universal orientation of a bundle of rank `n`: a continuous family of orientations of the
fibres, given by the signs of the frames, such that the frames of each sign form a weakly
contractible space. -/
structure IsUniversalOrientation (ω : ∀ x, (Fin n → E x) → SignType) : Prop where
  isOrientationSign x : IsOrientationSign (ω x)
  eventually {s : SignType} (hs : s ≠ 0) {p} (hp : p ∈ signTuples ω s) :
    ∀ᶠ q in 𝓝 p, ∀ s', q ∈ signTuples ω s' → s' = s
  extend {s : SignType} (hs : s ≠ 0) {m : ℕ} (f : C(Cube.boundary (Fin m), signTuples ω s)) :
    ∃ g : C(Fin m → unitInterval, signTuples ω s), ∀ z : Cube.boundary (Fin m), g z = f z

variable (σ : PBordSimplex r n d k l) (f : verticalTuples (Fin n) σ.M → SignType)
  (ω : ∀ x, (Fin n → E x) → SignType)

/-- The points of a family of oriented bordisms with an isomorphism of oriented vector spaces from
the vertical tangent space to a fibre of the bundle, given by the images of the projected
vectors. -/
def structureSpace : Set (σ.M × X × ((Fin r → ℝ) × (Fin d → ℝ) →
    TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :=
  {y | ∃ L : verticalSpace σ.M y.1 ≃ₗ[ℝ] E y.2.1, (∀ v, ω _ (fun i => L (v i)) = σ.signAt f y.1 v) ∧
    ∀ v, y.2.2 v = ⟨y.2.1, L (StructureExtension.proj σ y.1 v)⟩}

variable {σ f ω}

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] in
theorem exists_equiv_of_mem_structureSpace
    {y : σ.M × X × ((Fin r → ℝ) × (Fin d → ℝ) → TotalSpace (EuclideanSpace ℝ (Fin n)) E)}
    (hy : y ∈ structureSpace σ f ω) {x : σ.M} (hx : y.1 = x) :
    ∃ L : verticalSpace σ.M x ≃ₗ[ℝ] E y.2.1, (∀ v, ω _ (fun i => L (v i)) = σ.signAt f x v) ∧
      ∀ v, y.2.2 v = ⟨y.2.1, L (StructureExtension.proj σ x v)⟩ := by
  subst hx
  exact hy

variable [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The image of a moving vector is continuous. -/
theorem continuous_structureSpace_apply {Z : Type*} [TopologicalSpace Z]
    {c : Z → σ.M × X × ((Fin r → ℝ) × (Fin d → ℝ) → TotalSpace (EuclideanSpace ℝ (Fin n)) E)}
    (hc : Continuous c) (hcm : ∀ z, c z ∈ structureSpace σ f ω) {v : Z → (Fin r → ℝ) × (Fin d → ℝ)}
    (hv : Continuous v) : Continuous fun z => (c z).2.2 (v z) := by
  choose L _ hL using hcm
  let b := finBasis ℝ ((Fin r → ℝ) × (Fin d → ℝ))
  have e : ∀ z, (c z).2.2 (v z) = ⟨(c z).2.1, ∑ i, b.coord i (v z) •
      L z (StructureExtension.proj σ (c z).1 (b i))⟩ := fun z => by
    rw [hL]
    conv_lhs => rw [← b.sum_equivFun (v z)]
    simp only [map_sum, map_smul]
    rfl
  refine (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) Finset.univ
    (f := fun z => (c z).2.1) (by fun_prop) (c := fun i z => b.coord i (v z))
    (v := fun i z => L z (StructureExtension.proj σ (c z).1 (b i)))
    (fun i _ => (b.coord i).continuous_of_finiteDimensional.comp hv) fun i _ => ?_).congr
      fun z => (e z).symm
  exact (((continuous_apply (b i)).comp (continuous_snd.comp (continuous_snd.comp hc))).congr
    fun z => hL z (b i))

/-- The point below a point of the space of structures. -/
def structurePoint : C(structureSpace σ f ω, σ.M) :=
  ⟨fun y => y.1.1, by fun_prop⟩

/-- **Structures over cubes.**  A cube in a family of oriented bordisms lifts to the space of
structures for a universal orientation, extending a lift of the boundary. -/
theorem hasCubeLifts_structurePoint (hω : IsUniversalOrientation ω)
    (hf : (orientedKind n k).Mem σ f) :
    HasCubeLifts (structurePoint : C(structureSpace σ f ω, σ.M)) := fun m b a ha => by
  obtain ⟨B, hB, hBr⟩ := σ.exists_basis_cube b
  let q (y : Fin m → unitInterval) : verticalTuples (Fin n) σ.M :=
    ⟨(b y, fun i => B y i), (b y).2, fun i => (B y i).2⟩
  have hq : Continuous q := Continuous.subtype_mk
    ((continuous_subtype_val.comp b.continuous).prodMk (continuous_pi hB)) _
  have hq₀ : ∀ y, f (q y) ≠ 0 := fun y => (hf.1 (b y)).apply_basis_ne_zero (B y)
  have hlc : IsLocallyConstant fun y => f (q y) := (IsLocallyConstant.iff_eventually_eq _).2
    fun y => ((hf.2 _ (hq₀ y)).preimage hq).mem_nhds rfl
  obtain ⟨s, hs, hqs⟩ : ∃ s ≠ 0, ∀ y, f (q y) = s := ⟨_, hq₀ 0, fun y =>
    hlc.apply_eq_of_preconnectedSpace y 0⟩
  choose L hL hLv using fun z => exists_equiv_of_mem_structureSpace (a z).2 (ha z)
  let U : C(Cube.boundary (Fin m), signTuples ω s) :=
    ⟨fun z => ⟨((a z).1.2.1, fun i => (a z).1.2.2 (B z i)), fun i => L z (B z i),
      (hL z _).trans (hqs z), fun i => by rw [hLv, StructureExtension.proj_apply]⟩,
      Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_pi fun i =>
        continuous_structureSpace_apply (continuous_subtype_val.comp a.continuous)
          (fun z => (a z).2) ((hB i).comp continuous_subtype_val))) _⟩
  obtain ⟨g, hg⟩ := hω.extend hs U
  choose e he hge using fun y => (g y).2
  let t (x : X) : E x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (Trivialization.continuousLinearEquivAt ℝ
    (trivializationAt (EuclideanSpace ℝ (Fin n)) E x) x (mem_baseSet_trivializationAt _ _ x)).1
  have hfin : ∀ x, Fintype.card (Fin n) = finrank ℝ (E x) := fun x => by
    rw [(t x).finrank_eq, finrank_euclideanSpace]
  have := fun x => (t x).symm.finiteDimensional
  have hei : ∀ y, LinearIndependent ℝ (e y) := fun y =>
    (hω.isOrientationSign _).linearIndependent ((he y).trans_ne hs)
  let B' (y : Fin m → unitInterval) : Basis (Fin n) ℝ (E (g y).1.1) :=
    .mk (hei y) ((hei y).span_eq_top_of_card_eq_finrank' (hfin _)).ge
  have hB' : ∀ y, ⇑(B' y) = e y := fun y => Basis.coe_mk _ _
  let T (y : Fin m → unitInterval) : verticalSpace σ.M (b y) ≃ₗ[ℝ] E (g y).1.1 :=
    (B y).equiv (B' y) (Equiv.refl _)
  have hTB : ∀ y i, T y (B y i) = e y i := fun y i => by
    rw [← hB']
    exact (B y).equiv_apply i (B' y) (Equiv.refl _)
  have hT : ∀ y v, T y v = ∑ i, (B y).repr v i • e y i := fun y v => by
    conv_lhs => rw [← (B y).sum_repr v]
    simp only [map_sum, map_smul, hTB]
  refine ⟨⟨fun y => ⟨(b y, (g y).1.1, fun v => ⟨(g y).1.1,
    ∑ i, (B y).repr (StructureExtension.proj σ (b y) v) i • e y i⟩), T y, fun v => ?_, fun v => ?_⟩,
      ?_⟩, fun z => Subtype.ext (Prod.ext (ha z).symm (Prod.ext ?_ (funext fun v => ?_))),
        fun u => rfl⟩
  · refine congrFun (((hω.isOrientationSign _).comp (T y)).eq_of_basis (hf.1 (b y)) (B y) ?_) v
    simp only [hTB]
    exact (he y).trans (hqs y).symm
  · rw [hT]
  · refine Continuous.subtype_mk (Continuous.prodMk b.continuous (Continuous.prodMk (by fun_prop)
      (continuous_pi fun v => ?_))) _
    exact continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) Finset.univ
      (f := fun y => (g y).1.1) (by fun_prop)
      (c := fun i y => (B y).repr (StructureExtension.proj σ (b y) v) i) (v := fun i y => e y i)
      (fun i _ => hBr i v) fun i _ => (Continuous.congr (by fun_prop) fun y => hge y i)
  · exact congrArg (fun p => p.1.1) (hg z)
  · have key : ∀ {x x' : X} (_ : x = x') {w : Fin n → E x} {w' : Fin n → E x'} (c : Fin n → ℝ),
        (∀ i, (⟨x, w i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨x', w' i⟩) →
          (⟨x, ∑ i, c i • w i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
            ⟨x', ∑ i, c i • w' i⟩ := by
      rintro x _ rfl w w' c h
      simp only [fun i => TotalSpace.mk_inj.1 (h i)]
    refine (key (congrArg (fun p => p.1.1) (hg z)) (w' := fun i => L z (B z i)) _ fun i => ?_).trans
      ?_
    · rw [← hge]
      refine (congrArg (fun p => p.1.2 i) (hg z)).trans ((hLv z _).trans ?_)
      rw [StructureExtension.proj_apply]
      rfl
    · rw [hLv]
      refine congrArg (TotalSpace.mk _) ?_
      conv_rhs => rw [← (B z).sum_repr (StructureExtension.proj σ (b z) v)]
      simp only [map_sum, map_smul]

/-- The signs of the frames of the vertical tangent spaces for the orientation of a tangential
structure. -/
def StrSimplex.sign (τ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k l)
    (ω : ∀ x, (Fin n → E x) → SignType) (q : verticalTuples (Fin n) τ.M) : SignType :=
  ω (τ.base ⟨q.1.1, q.2.1⟩) fun i => τ.triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2 i, q.2.2 i⟩

/-- **Structures extend from the faces.**  A family of oriented bordisms has a structure for a
universal orientation, which extends one given over the faces of the simplex. -/
theorem exists_extend_of_mem_structureSpace (hω : IsUniversalOrientation ω)
    (hf : (orientedKind n k).Mem σ f)
    {g : σ.M → X × ((Fin r → ℝ) × (Fin d → ℝ) → TotalSpace (EuclideanSpace ℝ (Fin n)) E)}
    (hg : ContinuousOn g {x | ∃ i, x.1.2.2.1 i = 0})
    (hgm : ∀ x : σ.M, (∃ i, x.1.2.2.1 i = 0) → (x, g x) ∈ structureSpace σ f ω) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k l, τ.toPBordSimplex = σ ∧
      (∀ q hq, τ.sign ω q = f ⟨q.1, hq⟩) ∧ ∀ x : σ.M, (∃ i, x.1.2.2.1 i = 0) → ∀ v hv,
        τ.total ⟨(x, v), hv⟩ = (g x).2 v := by
  classical
  have hp := hasCubeLifts_structurePoint hω hf
  let g' (x : σ.M) : structureSpace σ f ω :=
    if h : ∃ i, x.1.2.2.1 i = 0 then ⟨(x, g x), hgm x h⟩ else (hp.nonempty x).some
  have hg' : ∀ x : σ.M, (∃ i, x.1.2.2.1 i = 0) → (g' x).1 = (x, g x) := fun x hx =>
    congrArg Subtype.val (dif_pos hx)
  obtain ⟨c, hcg, hc⟩ := hp.exists_lift_of_hasWalls (g := .id σ.M) (g₀ := g') σ.hasWalls
    (IsInducing.subtypeVal.continuousOn_iff.2 ((continuousOn_id.prodMk hg).congr hg'))
    fun x hx => congrArg Prod.fst (hg' x hx)
  choose L hL hLv using fun x => exists_equiv_of_mem_structureSpace (x := x) (c x).2 (hc x)
  have hLc : ∀ (x : σ.M) (v : verticalSpace σ.M x), (⟨(c x).1.2.1, L x v⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E) = (c x).1.2.2 v := fun x v => by
    rw [hLv, StructureExtension.proj_apply]
  refine ⟨.ofContinuous σ (fun x => (c x).1.2.1) (by fun_prop) L ?_, rfl, fun q hq => hL _ _,
    fun x hx v hv => (hLc x ⟨v, hv.2⟩).trans (congrArg (fun y => y.2.2 v)
      ((congrArg Subtype.val (hcg x hx)).trans (hg' x hx)))⟩
  have hπ : Continuous fun q : verticalBundle σ.M => (⟨q.1.1, q.2.1⟩ : σ.M) :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  exact (continuous_structureSpace_apply (continuous_subtype_val.comp (c.continuous.comp hπ))
    (fun q => (c _).2) (continuous_snd.comp continuous_subtype_val)).congr fun q =>
      (hLc ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).symm

end HigherBord
