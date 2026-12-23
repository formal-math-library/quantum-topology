import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.OrthogonalAction
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Parametrised

/-!
# Thom spectra of linear isometries

For a representation `V` and a universe `U`, let `M_V` be the Thom spectrum of the linear isometries
`V ⊗ U → U`.
-/

open CategoryTheory CoordinateFree CoordinateFreeOrthogonalSpectrum TensorProduct

noncomputable section

namespace ComplementaryLemmas

open GLSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

variable (𝒰) in
/-- A unit vector of `U` that is fixed by `G`. It gives the copy `V ⊗ ℝ` of a representation `V` in
`V ⊗ U`. -/
structure FixedUnitVector where
  /-- The vector. -/
  vector : U
  norm_eq_one : ‖vector‖ = 1
  act_eq : ∀ g, 𝒰.act g vector = vector

namespace FixedUnitVector

variable (e : FixedUnitVector 𝒰)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem ne_zero : e.vector ≠ 0 := fun h => by
  have := e.norm_eq_one
  rw [h, norm_zero] at this
  exact zero_ne_one this

variable (V W Z : GInnerProductSpace.{0, 0} G)

theorem exists_thom : ∃ (M : GLSpectrum 𝒰) (k : ThomFamily (tensorCopy V.carrier e.vector) M.obj),
    (∀ {W : 𝒰.indexingSet} (g : G) (p : ThomPoint (tensorCopy V.carrier e.vector) W.1),
      k.map (p.conj (tensorAct V.act 𝒰) 𝒰.act (tensorAct_mem_tensorCopy V.act 𝒰 e.act_eq) W.2.2 g) =
        M.obj.act W g (k.map p)) ∧
    IsGeneratedBy M (fun W (p : ThomPoint (tensorCopy V.carrier e.vector) W.1) => k.map p) ∧
    ∀ (Z : GLSpectrum 𝒰) (k' : ThomFamily (tensorCopy V.carrier e.vector) Z.obj),
      ∃! f : M ⟶ Z, k.postcomp f.hom = k' :=
  exists_thomSpectrum (tensorAct_mem_tensorCopy V.act 𝒰 e.act_eq)
    (isTameAction_tensorAct V.continuous_act 𝒰)

/-- The Thom spectrum `M_V` of the isometries `V ⊗ U → U`: the universal `𝕃`-spectrum with a point
of its space at `W` for each pair `(f, w)` of a linear isometry `f : V ⊗ U → U` that takes `V ⊗ e`
into `W` and a vector `w` of `W` orthogonal to its image.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Theorem 3.10 (construction).
Catalogue: ht-con-the-functors-n-and-n-between-orthogonal-g-spectra-and-sg-mod. -/
def thom : GLSpectrum 𝒰 := (e.exists_thom V).choose

/-- The points of `M_V` of the pairs `(f, w)`. -/
def thomFamily : ThomFamily (tensorCopy V.carrier e.vector) (e.thom V).obj :=
  (e.exists_thom V).choose_spec.choose

variable {V W Z}

theorem thom_hom_ext {M : GLSpectrum 𝒰} {f f' : e.thom V ⟶ M}
    (h : (e.thomFamily V).postcomp f.hom = (e.thomFamily V).postcomp f'.hom) : f = f' :=
  ((e.exists_thom V).choose_spec.choose_spec.2.2 M _).unique h rfl

/-- The map out of `M_V` of a family of points. -/
def thomLift {M : GLSpectrum 𝒰} (k : ThomFamily (tensorCopy V.carrier e.vector) M.obj) :
    e.thom V ⟶ M :=
  ((e.exists_thom V).choose_spec.choose_spec.2.2 M k).choose

theorem thomFamily_lift {M : GLSpectrum 𝒰} (k : ThomFamily (tensorCopy V.carrier e.vector) M.obj) :
    (e.thomFamily V).postcomp (e.thomLift k).hom = k :=
  ((e.exists_thom V).choose_spec.choose_spec.2.2 M k).choose_spec.1

variable (V W) in
/-- The maps `M_W → M_V` of the morphisms from `V` to `W`, as one map to a cotensor. -/
def thomCotensor :
    e.thom W ⟶ ⟨(e.thom V).obj.cotensor (OrthogonalEmbeddingSpace V.carrier W.carrier),
      GLPrespectrum.isSpectrum_cotensor (e.thom V).property⟩ :=
  e.thomLift ((e.thomFamily V).precomp e.ne_zero)

/-- The map `M_W → M_V` of a morphism from `V` to `W`, the precomposition with `(f ⊗ 1, w ⊗ e)`. -/
def thomMap (b : OrthogonalEmbeddingSpace V.carrier W.carrier) : e.thom W ⟶ e.thom V :=
  e.thomCotensor V W ≫ ObjectProperty.homMk ((e.thom V).obj.cotensorEval b)

theorem thomMap_map (b : OrthogonalEmbeddingSpace V.carrier W.carrier) {A : 𝒰.indexingSet}
    (q : ThomPoint (tensorCopy W.carrier e.vector) A.1) :
    (e.thomMap b).hom.toHom.map A ((e.thomFamily W).map q) =
      b.elim ((e.thom V).obj.base A) fun b =>
        (e.thomFamily V).map (q.comp ((embeddingPair b).tensor e.vector)) := by
  have h : (e.thomFamily W).postcomp (e.thomCotensor V W).hom =
      (e.thomFamily V).precomp e.ne_zero := e.thomFamily_lift _
  have h' : ((e.thomFamily W).postcomp (e.thomCotensor V W).hom).map q =
      ((e.thomFamily V).precomp e.ne_zero).map q := by rw [h]
  exact congrArg (fun s : C(OrthogonalEmbeddingSpace V.carrier W.carrier, (e.thom V).obj.space A) =>
    s b) h'

theorem thomMap_id : e.thomMap (OrthogonalEmbeddingSpace.id V.carrier) = 𝟙 (e.thom V) := by
  refine e.thom_hom_ext (ThomFamily.map_injective fun {A} q => (e.thomMap_map _ q).trans ?_)
  refine congrArg (fun q => (e.thomFamily V).map q) (ThomPoint.ext (fun x => ?_) ?_)
  · exact congrArg q.isometry (LinearMap.congr_fun (LinearMap.rTensor_id _ _) x)
  · refine (congrArg (· + q.vector) ((congrArg q.isometry (TensorProduct.zero_tmul _ _)).trans
      (map_zero q.isometry.toLinearIsometry))).trans (zero_add _)

theorem thomMap_comp (b : OrthogonalEmbeddingSpace V.carrier W.carrier)
    (c : OrthogonalEmbeddingSpace W.carrier Z.carrier) :
    e.thomMap (b.comp c) = e.thomMap c ≫ e.thomMap b := by
  refine e.thom_hom_ext (ThomFamily.map_injective fun {A} q => (e.thomMap_map _ q).trans
    (Eq.symm ((congrArg ((e.thomMap b).hom.toHom.map A) (e.thomMap_map c q)).trans ?_)))
  induction c using OnePoint.rec with
  | infty =>
    refine ((e.thomMap b).hom.toHom.map_base A).trans ?_
    induction b using OnePoint.rec <;> rfl
  | coe c =>
    refine (e.thomMap_map b _).trans ?_
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b =>
      refine congrArg (fun q => (e.thomFamily V).map q) ((ThomPoint.comp_assoc _ _ _).trans ?_)
      exact congrArg q.comp (ThomPoint.tensor_comp _ _ _).symm

theorem thomFamily_conj (g : G) {A : 𝒰.indexingSet}
    (q : ThomPoint (tensorCopy V.carrier e.vector) A.1) :
    (e.thomFamily V).map (q.conj (tensorAct V.act 𝒰) 𝒰.act
        (tensorAct_mem_tensorCopy V.act 𝒰 e.act_eq) A.2.2 g) =
      (e.thom V).obj.act A g ((e.thomFamily V).map q) :=
  (e.exists_thom V).choose_spec.choose_spec.1 g q

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem tensor_conj (g : G) (b : OrthogonalComplementBundle V.carrier W.carrier) :
    (embeddingPair (GThomCat.conj g b)).tensor e.vector =
      ((embeddingPair b).tensor e.vector).conj (tensorAct V.act 𝒰) (tensorAct W.act 𝒰)
        (tensorAct_mem_tensorCopy V.act 𝒰 e.act_eq) (tensorAct_mem_tensorCopy W.act 𝒰 e.act_eq)
        g := by
  refine ThomPoint.ext (fun x => ?_) (congrArg (W.act g b.1.2 ⊗ₜ[ℝ] ·) (e.act_eq g).symm)
  let f := ((embeddingPair (GThomCat.conj g b)).tensor e.vector).isometry.toLinearIsometry
  let f' := (((embeddingPair b).tensor e.vector).conj (tensorAct V.act 𝒰) (tensorAct W.act 𝒰)
    (tensorAct_mem_tensorCopy V.act 𝒰 e.act_eq) (tensorAct_mem_tensorCopy W.act 𝒰 e.act_eq)
      g).isometry.toLinearIsometry
  change f x = f' x
  induction x with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul v u =>
    change W.act g (b.1.1 (V.act g⁻¹ v)) ⊗ₜ[ℝ] u =
      W.act g (b.1.1 (V.act g⁻¹ v)) ⊗ₜ[ℝ] 𝒰.act g (𝒰.act g⁻¹ u)
    rw [map_inv 𝒰.act]
    exact congrArg (W.act g (b.1.1 (V.act g⁻¹ v)) ⊗ₜ[ℝ] ·) ((𝒰.act g).apply_symm_apply u).symm

/-- The maps `M_W → M_V` are compatible with conjugation. -/
theorem thomMap_conj (g : G) (b : OrthogonalEmbeddingSpace V.carrier W.carrier) :
    e.thomMap (OnePoint.map (GThomCat.conj g) b) = g • e.thomMap b := by
  refine e.thom_hom_ext (ThomFamily.map_injective fun {A} q => (e.thomMap_map _ q).trans ?_)
  change _ = (e.thom V).obj.act A g ((e.thomMap b).hom.toHom.map A
    ((e.thom W).obj.act A g⁻¹ ((e.thomFamily W).map q)))
  rw [← thomFamily_conj, thomMap_map]
  induction b using OnePoint.rec with
  | infty => exact ((e.thom V).obj.act_base A g).symm
  | coe b =>
    refine Eq.trans ?_ (e.thomFamily_conj g _)
    refine congrArg (fun q => (e.thomFamily V).map q) ?_
    rw [ThomPoint.conj_comp (β := tensorAct W.act 𝒰)
      (hW := tensorAct_mem_tensorCopy W.act 𝒰 e.act_eq), ← ThomPoint.conj_mul, mul_inv_cancel,
      ThomPoint.conj_one, ← tensor_conj]

end FixedUnitVector

/-- The map to the base points. -/
def GLPrespectrum.baseMap (X Y : GLPrespectrum 𝒰) : X ⟶ Y where
  toHom :=
    { map V := .const _ (Y.base V)
      map_base _ := rfl
      map_structureMap V W h p := (Y.structureMap_base V W h p.2).symm }
  map_isom p _ := (Y.isom_base p).symm

/-- An inner product space with the trivial action. -/
abbrev trivialRep (G : Type) [Group G] [TopologicalSpace G] (V : LinearIsometryEquivCat.{0}) :
    GInnerProductSpace.{0, 0} G where
  carrier := V.carrier
  act := 1
  continuous_act _ := continuous_const

/-- Conjugation is continuous on spaces of maps, for a locally compact group. -/
theorem continuous_conj_map {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TopologicalSpace X] [TopologicalSpace Y] (a : G → C(X, X))
    (ha : Continuous fun p : G × X => a p.1 p.2) (b : G → C(Y, Y))
    (hb : Continuous fun p : G × Y => b p.1 p.2) :
    Continuous fun p : G × C(X, Y) => (b p.1).comp (p.2.comp (a p.1⁻¹)) :=
  (ContinuousMap.continuous_postcomp (X := X) (⟨_, hb⟩ : C(G × Y, Y))).comp
    (ContinuousMap.continuous_prodMk_const.comp (continuous_fst.prodMk
      ((continuous_comp_family a ha).comp (continuous_snd.prodMk continuous_fst.inv))))

end ComplementaryLemmas
