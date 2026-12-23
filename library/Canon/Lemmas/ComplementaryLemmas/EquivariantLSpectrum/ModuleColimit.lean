import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Parametrised

/-!
# Weighted families of maps

Let `X i` be spaces on which `G` acts. We consider families with a map `S i → N` for each point of
`X i`, continuous along compact Hausdorff spaces over `X i`.
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- A levelwise continuous map that commutes with the linear isometries, as a map of
`𝕃`-prespectra. -/
def GLPrespectrum.homOfIsom {X Y : GLPrespectrum 𝒰} (f : ∀ V, C(X.space V, Y.space V))
    (hb : ∀ V, f V (X.base V) = Y.base V)
    (hi : ∀ {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) x, f W (X.isom p x) = Y.isom p (f V x)) :
    X ⟶ Y where
  toHom :=
    { map := f
      map_base := hb
      map_structureMap := fun V W h q => by
        obtain ⟨x, a⟩ := q
        induction a using OnePoint.rec with
        | infty => rw [X.structureMap_infty, Y.structureMap_infty, hb]
        | coe a => rw [← X.isom_translation, ← Y.isom_translation, hi] }
  map_isom := hi

section Continuity

/-- The part of a Thom space over a compact set of linear isometries is locally compact away from
`∞`. -/
theorem ThomPoint.weaklyLocallyCompactSpace_part {E F : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (V : Submodule ℝ E)
    (W : Submodule ℝ F) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {K : Set (LinearIsometrySpace E F)} (hK : IsCompact K) :
    WeaklyLocallyCompactSpace {p : ThomPoint V W // p.isometry ∈ K} where
  exists_compact_mem_nhds p := by
    have hc : Continuous fun q : {p : ThomPoint V W // p.isometry ∈ K} => ‖q.1.vector‖ :=
      (ThomPoint.continuous_vector.comp continuous_subtype_val).norm
    refine ⟨{q | ‖q.1.vector‖ ≤ ‖p.1.vector‖ + 1}, Subtype.isCompact_iff.2 ?_,
      Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds (lt_add_one ‖p.1.vector‖))
        fun q (hq : ‖q.1.vector‖ < _) => hq.le⟩
    have he : Subtype.val '' {q : {p : ThomPoint V W // p.isometry ∈ K} |
          ‖q.1.vector‖ ≤ ‖p.1.vector‖ + 1} =
        {q : ThomPoint V W | q.isometry ∈ K ∧ ‖q.vector‖ ≤ ‖p.1.vector‖ + 1} :=
      Set.ext fun q => ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun h => ⟨⟨q, h.1⟩, h.2, rfl⟩⟩
    exact he ▸ ThomPoint.isCompact_part hK _

variable {S Z : GLSpectrum 𝒰}

end Continuity

section Family

variable {I : Type} (S : I → GLSpectrum 𝒰) (X : I → Type)

/-- The points `(x, s)` of the spaces `X i × (S i)_V`. -/
def WeightedPoint (V : 𝒰.indexingSet) : Type := Σ i, X i × (S i).obj.space V

instance [∀ i, MulAction G (X i)] (V : 𝒰.indexingSet) : MulAction G (WeightedPoint S X V) where
  smul g t := ⟨t.1, g • t.2.1, (S t.1).obj.act V g t.2.2⟩
  one_smul t := congrArg (Sigma.mk t.1)
    (Prod.ext (one_smul G t.2.1) ((S t.1).obj.act_one V t.2.2))
  mul_smul g h t := congrArg (Sigma.mk t.1)
    (Prod.ext (mul_smul g h t.2.1) ((S t.1).obj.act_mul V g h t.2.2))

variable {S X} [∀ i, TopologicalSpace (X i)] (R : ∀ i j, X i → X j → (S j ⟶ S i) → Prop)

/-- A family of points of an `𝕃`-spectrum that comes from maps out of the `S i`, one for each point
of `X i`, which are continuous along compact Hausdorff spaces over `X i` and satisfy the
relations. -/
structure IsWeightedFamily (Z : GLSpectrum 𝒰) (φ : ∀ V, WeightedPoint S X V → Z.obj.space V) :
    Prop where
  continuous : ∀ i V (C : Type) [TopologicalSpace C] [CompactSpace C] [T2Space C] (x : C(C, X i)),
    Continuous fun q : C × (S i).obj.space V => φ V ⟨i, x q.1, q.2⟩
  base : ∀ i x V, φ V ⟨i, x, (S i).obj.base V⟩ = Z.obj.base V
  isom : ∀ i x {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) s,
    φ W ⟨i, x, (S i).obj.isom p s⟩ = Z.obj.isom p (φ V ⟨i, x, s⟩)
  relation : ∀ {i j x y b}, R i j x y b →
    ∀ V s, φ V ⟨j, y, s⟩ = φ V ⟨i, x, b.hom.toHom.map V s⟩

namespace IsWeightedFamily

variable {R} {Z : GLSpectrum 𝒰} {φ : ∀ V, WeightedPoint S X V → Z.obj.space V}

/-- The maps to the cotensor that a weighted family gives along a compact Hausdorff space. -/
def cotensor (h : IsWeightedFamily R Z φ) {i : I} {C : Type} [TopologicalSpace C] [CompactSpace C]
    [T2Space C] (x : C(C, X i)) : (S i).obj ⟶ Z.obj.cotensor C :=
  GLPrespectrum.homOfIsom
    (fun V => (ContinuousMap.curry ⟨fun q : (S i).obj.space V × C => φ V ⟨i, x q.2, q.1⟩,
      (h.continuous i V C x).comp continuous_swap⟩ : C((S i).obj.space V, C(C, Z.obj.space V))))
    (fun V => ContinuousMap.ext fun c => h.base i (x c) V)
    fun p s => ContinuousMap.ext fun c => h.isom i (x c) p s

/-- The map of a point of `X i`. -/
def hom (h : IsWeightedFamily R Z φ) (i : I) (x : X i) : S i ⟶ Z :=
  ObjectProperty.homMk (h.cotensor (.const PUnit x) ≫ Z.obj.cotensorEval PUnit.unit)

end IsWeightedFamily

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [∀ i, MulAction G (X i)]
  [∀ i, ContinuousSMul G (X i)] {R}

/-- The weighted families are a stable property if the relations are invariant. -/
theorem isStableProperty_isWeightedFamily
    (hR : ∀ {i j x y b} (g : G), R i j x y b → R i j (g • x) (g • y) (g • b)) :
    IsStableProperty fun (Z : GLSpectrum 𝒰) (φ : ∀ V, WeightedPoint S X V → Z.obj.space V) =>
      IsWeightedFamily R Z φ := by
  refine ⟨fun Z φ h => ?_, fun {Z Z'} j hj φ h => ?_, fun {Z φ} h => ?_⟩
  · exact ⟨fun i V C _ _ _ x => continuous_pi fun k => (h k).continuous i V C x,
      fun i x V => funext fun k => (h k).base i x V,
      fun i x V W p s => funext fun k => (h k).isom i x p s,
      fun hr V s => funext fun k => (h k).relation hr V s⟩
  · exact ⟨fun i V C _ _ _ x => (hj V).continuous_iff.2 (h.continuous i V C x),
      fun i x V => (hj V).injective ((h.base i x V).trans (j.hom.toHom.map_base V).symm),
      fun i x V W p s => (hj W).injective ((h.isom i x p s).trans (j.hom.map_isom p _).symm),
      fun hr V s => (hj V).injective (h.relation hr V s)⟩
  · have hc (i : I) (V : 𝒰.indexingSet) (C : Type) [TopologicalSpace C] [CompactSpace C]
        [T2Space C] (x : C(C, X i)) : Continuous fun q : (C × (S i).obj.space V) × G =>
          φ V ⟨i, q.2 • x q.1.1, (S i).obj.act V q.2 q.1.2⟩ := by
      let x' : C(C × G, X i) := ⟨fun q => q.2 • x q.1,
        continuous_snd.smul (x.continuous.comp continuous_fst)⟩
      exact (h.continuous i V (C × G) x').comp (((continuous_fst.comp continuous_fst).prodMk
        continuous_snd).prodMk (((S i).obj.continuous_act V).comp (continuous_snd.prodMk
          (continuous_snd.comp continuous_fst))))
    refine ⟨fun V t => ?_, ?_, ?_, ?_, ?_⟩
    · exact (hc t.1 V PUnit (.const _ t.2.1)).comp
        ((continuous_const (y := (PUnit.unit, t.2.2))).prodMk continuous_id)
    · exact fun i V C _ _ _ x => (ContinuousMap.curry ⟨_, hc i V C x⟩).continuous
    · exact fun i x V => ContinuousMap.ext fun g =>
        (congrArg (fun s => φ V ⟨i, g • x, s⟩) ((S i).obj.act_base V g)).trans (h.base i _ V)
    · exact fun i x V W p s => ContinuousMap.ext fun g =>
        (congrArg (fun s => φ W ⟨i, g • x, s⟩) ((S i).obj.isom_conj g p s).symm).trans
          (h.isom i _ _ _)
    · intro i j x y b hr V s
      have hs (g : G) : (S j).obj.act V g⁻¹ ((S j).obj.act V g s) = s := by
        rw [← (S j).obj.act_mul, inv_mul_cancel, (S j).obj.act_one]
      exact ContinuousMap.ext fun g => (h.relation (hR g hr) V _).trans
        (congrArg (fun s => φ V ⟨i, g • x, (S i).obj.act V g (b.hom.toHom.map V s)⟩) (hs g))

end Family

namespace SGModule

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {I : Type}
  {X : I → Type} [∀ i, TopologicalSpace (X i)]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- The values of maps of `𝕃`-spectra are continuous in the map. -/
theorem isInducing_map_obj (E E' : GLSpectrum 𝒰) :
    IsInducing fun (f : E ⟶ E') (V : 𝒰.indexingSet) => f.hom.toHom.map V :=
  (IsInducing.mk rfl (f := fun f : (GLPrespectrum.forget 𝒰).obj E.obj ⟶
    (GLPrespectrum.forget 𝒰).obj E'.obj => f.map)).comp
      ((IsInducing.mk rfl).comp (IsInducing.mk rfl))

end SGModule

end ComplementaryLemmas
