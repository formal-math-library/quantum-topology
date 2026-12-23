import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Universal

/-!
# Thom spectra of spaces of linear isometries exist

For a finite-dimensional subspace `V` of an inner product space `E` the Thom spaces `T_{V,W}` of the
isometries `E → U` with `f(V) ⊆ W` form an `𝕃`-prespectrum. A map from it to an `𝕃`-spectrum is a
family of points indexed by the pairs `(f, w)`.

## Main definitions

* `ComplementaryLemmas.ThomFamily`: these families.

## Main results

* `ComplementaryLemmas.exists_thomSpectrum`: there is a universal `𝕃`-spectrum with such a family.
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map from the Thom spaces `T_{V,W}` to an `𝕃`-prespectrum `Z`: points of `Z_W`, one for each
linear isometry `f : E → U` with `f(V) ⊆ W` and each vector of `W` orthogonal to `f(V)`. -/
@[ext]
structure ThomFamily (V : Submodule ℝ E) (Z : GLPrespectrum 𝒰) where
  /-- The point of `Z_W` of `(f, w)`. -/
  map : ∀ {W : 𝒰.indexingSet}, ThomPoint V W.1 → Z.space W
  map_comp : ∀ {W W' : 𝒰.indexingSet} (k : ThomPoint W.1 W'.1) (p : ThomPoint V W.1),
    map (k.comp p) = Z.isom k (map p)
  continuous_map : ∀ W : 𝒰.indexingSet,
    IsThomContinuous (Z.base W) fun (p : ThomPoint V W.1) (_ : Unit) => map p

namespace ThomFamily

variable {V : Submodule ℝ E}

/-- The composite of a family with a map of `𝕃`-prespectra. -/
def postcomp {Z Z' : GLPrespectrum 𝒰} (k : ThomFamily V Z) (f : Z ⟶ Z') : ThomFamily V Z' where
  map {W} p := f.toHom.map W (k.map p)
  map_comp q p := (congrArg (f.toHom.map _) (k.map_comp q p)).trans (f.map_isom q _)
  continuous_map W K hK := ((f.toHom.map W).continuous.comp (k.continuous_map W K hK)).congr
    fun q => by
      obtain ⟨q, c⟩ := q
      induction q using OnePoint.rec with
      | infty => exact f.toHom.map_base W
      | coe p => rfl

theorem map_injective {Z : GLPrespectrum 𝒰} {k k' : ThomFamily V Z}
    (h : ∀ {W : 𝒰.indexingSet} (p : ThomPoint V W.1), k.map p = k'.map p) : k = k' :=
  ThomFamily.ext (by
    funext W p
    exact h p)

end ThomFamily

variable {V : Submodule ℝ E} {α : G →* (E ≃ₗᵢ[ℝ] E)} (hV : ∀ g, ∀ v ∈ V, α g v ∈ V)

/-- The conjugation of pairs as an action. -/
@[instance_reducible]
def thomConjAction (W : 𝒰.indexingSet) : MulAction G (ThomPoint V W.1) where
  smul g p := p.conj α 𝒰.act hV W.2.2 g
  one_smul p := p.conj_one
  mul_smul g h p := p.conj_mul g h

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteDimensional ℝ V]

/-- The values of a family at the conjugates of pairs are continuous. -/
theorem ThomFamily.continuous_conj (hα : IsTameAction α) {Z : GLPrespectrum 𝒰} (k : ThomFamily V Z)
    (W : 𝒰.indexingSet) {K : Set (LinearIsometrySpace E U)} (hK : IsCompact K) :
    Continuous fun q : OnePoint {p : ThomPoint V W.1 // p.isometry ∈ K} × G =>
      q.1.elim (Z.base W) fun p => k.map (p.1.conj α 𝒰.act hV W.2.2 q.2) := by
  have := W.2.1
  obtain ⟨K', hK', h, hc⟩ := exists_isCompact_conj hα (isTameAction_act 𝒰) hV W.2.2 hK
  refine ((k.continuous_map W K' hK').comp ((hc.comp continuous_swap).prodMk
    (continuous_const (y := ())))).congr fun q => ?_
  obtain ⟨q, g⟩ := q
  induction q using OnePoint.rec <;> rfl

/-- The families of points that come from maps out of the Thom spaces are a stable property. -/
theorem isStableProperty_thomFamily (hα : IsTameAction α) :
    letI := thomConjAction (𝒰 := 𝒰) hV
    IsStableProperty fun (Z : GLSpectrum 𝒰) (φ : ∀ W : 𝒰.indexingSet, ThomPoint V W.1 →
      Z.obj.space W) => ∃ k : ThomFamily V Z.obj, (fun _ p => k.map p) = φ := by
  let := thomConjAction (𝒰 := 𝒰) hV
  refine ⟨fun Z φ h => ?_, fun {Z Z'} j hj φ h => ?_, fun {Z φ} h => ?_⟩
  · choose k hk using h
    refine ⟨{
      map := fun p i => (k i).map p
      map_comp := fun q p => funext fun i => (k i).map_comp q p
      continuous_map := fun W K hK => continuous_pi fun i =>
        ((k i).continuous_map W K hK).congr fun q => by
          obtain ⟨q, c⟩ := q
          induction q using OnePoint.rec <;> rfl }, ?_⟩
    funext W p i
    exact congrFun (congrFun (hk i) W) p
  · obtain ⟨k, hk⟩ := h
    have hφ {W : 𝒰.indexingSet} (p : ThomPoint V W.1) : j.hom.toHom.map W (φ W p) = k.map p :=
      (congrFun (congrFun hk W) p).symm
    refine ⟨{
      map := fun {W} p => φ W p
      map_comp := fun {W W'} q p => (hj W').injective ((hφ _).trans ((k.map_comp q p).trans
        ((congrArg _ (hφ p).symm).trans (j.hom.map_isom q _).symm)))
      continuous_map := fun W K hK => (hj W).continuous_iff.2
        ((k.continuous_map W K hK).congr fun q => ?_) }, rfl⟩
    obtain ⟨q, c⟩ := q
    induction q using OnePoint.rec with
    | infty => exact (j.hom.toHom.map_base W).symm
    | coe p => exact (hφ _).symm
  · obtain ⟨k, rfl⟩ := h
    have hc (W : 𝒰.indexingSet) (p : ThomPoint V W.1) :
        Continuous fun g : G => k.map (p.conj α 𝒰.act hV W.2.2 g) := by
      let s : OnePoint {p' : ThomPoint V W.1 // p'.isometry ∈
          ({p.isometry} : Set (LinearIsometrySpace E U))} := OnePoint.some ⟨p, Set.mem_singleton _⟩
      exact (k.continuous_conj hV hα W isCompact_singleton).comp
        ((continuous_const (y := s)).prodMk continuous_id)
    refine ⟨hc, {
      map := fun {W} p =>
        (⟨fun g => k.map (p.conj α 𝒰.act hV W.2.2 g), hc W p⟩ : C(G, Z.obj.space W))
      map_comp := fun {W W'} q p => ContinuousMap.ext fun g => ?_
      continuous_map := fun W K hK => ?_ }, rfl⟩
    · exact (congrArg (fun p : ThomPoint V W'.1 => k.map p) (q.conj_comp g p)).trans
        (k.map_comp (q.conj 𝒰.act 𝒰.act W.2.2 W'.2.2 g) (p.conj α 𝒰.act hV W.2.2 g))
    · refine ((ContinuousMap.curry ⟨_, k.continuous_conj hV hα W hK⟩).continuous.comp
        continuous_fst).congr fun q => ContinuousMap.ext fun g => ?_
      obtain ⟨q, c⟩ := q
      induction q using OnePoint.rec <;> rfl

/-- The Thom spectrum of the spaces of isometries `E → U`: a universal `𝕃`-spectrum with a map from
the Thom spaces `T_{V,W}`; the map is equivariant. -/
theorem exists_thomSpectrum (hα : IsTameAction α) :
    ∃ (M : GLSpectrum 𝒰) (e : ThomFamily V M.obj),
      (∀ {W : 𝒰.indexingSet} (g : G) (p : ThomPoint V W.1),
        e.map (p.conj α 𝒰.act hV W.2.2 g) = M.obj.act W g (e.map p)) ∧
      IsGeneratedBy M (fun W (p : ThomPoint V W.1) => e.map p) ∧
      ∀ (Z : GLSpectrum 𝒰) (k : ThomFamily V Z.obj), ∃! f : M ⟶ Z, e.postcomp f.hom = k := by
  let := thomConjAction (𝒰 := 𝒰) hV
  obtain ⟨M, _, ⟨e, rfl⟩, hG, hgen, huniv⟩ :=
    exists_universal (isStableProperty_thomFamily (𝒰 := 𝒰) hV hα)
  refine ⟨M, e, fun {W} g p => hG W g p, hgen, fun Z k => ?_⟩
  obtain ⟨f, hf, hf'⟩ := huniv Z (fun _ p => k.map p) ⟨k, rfl⟩
  exact ⟨f, ThomFamily.map_injective fun {W} p => hf W p, fun f' h' => hf' f' fun W p =>
    congrArg (fun k : ThomFamily V Z.obj => k.map p) h'⟩

end ComplementaryLemmas
