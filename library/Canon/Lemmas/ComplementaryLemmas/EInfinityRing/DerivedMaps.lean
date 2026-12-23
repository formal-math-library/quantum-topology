import Canon.AlgebraicTopology.Spectrum.EInfinityRing.CofibrantReplacement
import Canon.Lemmas.ComplementaryLemmas.Topology.CubeProduct

universe u

open CategoryTheory Limits DeltaGeneratedQuillen
open scoped Topology Topology.Homotopy unitInterval

namespace ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}} {A B B' : EInfinityRingSpace P}

/-- A map of `E∞` ring spaces is determined by its values. -/
theorem hom_ext {f g : EInfinityRingSpace.Hom A B}
    (h : ∀ x, f.toContinuousMap x = g.toContinuousMap x) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

/-- The cofibrant replacement of a map is the only map over it that respects chosen lifts. -/
theorem eq_cofibrantReplacementMap {f : EInfinityRingSpace.Hom A B}
    (g : FilledRing.HomOver f (cofibrantReplacement A) (cofibrantReplacement B)) :
    g = cofibrantReplacementMap f :=
  FilledRing.exists_unique_homOver.choose_spec g

/-- The cofibrant replacement of the identity is the identity. -/
theorem cofibrantReplacementMap_id (A : EInfinityRingSpace P) :
    (cofibrantReplacementMap (.id A)).hom = .id (cofibrantReplacement A).ring :=
  congrArg FilledRing.HomOver.hom (eq_cofibrantReplacementMap (𝟙 (cofibrantReplacement A))).symm

/-- The cofibrant replacement of a composite is the composite. -/
theorem cofibrantReplacementMap_comp (g : EInfinityRingSpace.Hom B B')
    (f : EInfinityRingSpace.Hom A B) :
    (cofibrantReplacementMap (g.comp f)).hom =
      (cofibrantReplacementMap g).hom.comp (cofibrantReplacementMap f).hom :=
  congrArg FilledRing.HomOver.hom (eq_cofibrantReplacementMap (f := g.comp f)
    { hom := (cofibrantReplacementMap g).hom.comp (cofibrantReplacementMap f).hom
      proj_hom := fun x => ((cofibrantReplacementMap g).proj_hom _).trans
        (congrArg g.toContinuousMap ((cofibrantReplacementMap f).proj_hom x))
      hom_fill := fun b c h t => (congrArg (cofibrantReplacementMap g).hom.toContinuousMap
        ((cofibrantReplacementMap f).hom_fill b c h t)).trans
          ((cofibrantReplacementMap g).hom_fill _ _ _ t) }).symm

/-- Composition with a map of `E∞` ring spaces, on mapping spaces. -/
def postcomp (A : EInfinityRingSpace P) (p : EInfinityRingSpace.Hom B B') :
    C(EInfinityRingSpace.Hom A B, EInfinityRingSpace.Hom A B') :=
  ⟨p.comp, continuous_induced_rng.2
    ((ContinuousMap.continuous_postcomp p.toContinuousMap).comp continuous_induced_dom)⟩

/-- A continuous family of maps, evaluated along a map from a locally compact space. -/
theorem continuous_eval_comp {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
    [LocallyCompactSpace L] (f : C(K, EInfinityRingSpace.Hom A B)) (x : C(L, A.carrier)) :
    Continuous fun q : L × K => (f q.2).toContinuousMap (x q.1) := by
  have h : Continuous fun k => (f k).toContinuousMap.comp x :=
    (ContinuousMap.continuous_precomp x).comp (continuous_induced_dom.comp f.continuous)
  exact continuous_eval.comp ((h.comp continuous_snd).prodMk continuous_fst)

section

variable (p : EInfinityRingSpace.Hom B B') {n : ℕ}
  (b : C(Cube.boundary (Fin n), EInfinityRingSpace.Hom (cofibrantReplacement A).ring B))
  (c : C(I^(Fin n), EInfinityRingSpace.Hom (cofibrantReplacement A).ring B'))

/-- The points of `Q A` with a lift of the cube of their images. -/
def liftSet : Subproduct (cofibrantReplacement A).ring (functions (I^(Fin n)) B) where
  set := {x | (∀ t, p.toContinuousMap ((evalAt t).toContinuousMap x.2) =
    (c t).toContinuousMap x.1) ∧ ∀ s : Cube.boundary (Fin n),
      (evalAt s.1).toContinuousMap x.2 = (b s).toContinuousMap x.1}
  add_mem o y := ⟨fun t => (p.isHom_add o _).trans ((congrArg _ (funext fun i => (y i).2.1 t)).trans
      ((c t).isHom_add o _).symm),
    fun s => (congrArg _ (funext fun i => (y i).2.2 s)).trans ((b s).isHom_add o _).symm⟩
  mul_mem o y := ⟨fun t => (p.isHom_mul o _).trans ((congrArg _ (funext fun i => (y i).2.1 t)).trans
      ((c t).isHom_mul o _).symm),
    fun s => (congrArg _ (funext fun i => (y i).2.2 s)).trans ((b s).isHom_mul o _).symm⟩

variable {p b c}

/-- Lifts of cubes of `Q A` to cubes of points with a lift of the cube of their images. -/
theorem exists_lift_liftSet (hp : HasCubeLifts p.toContinuousMap)
    (h : ∀ s : Cube.boundary (Fin n), c s = p.comp (b s)) {m : ℕ}
    (β : C(Cube.boundary (Fin m), (liftSet p b c).ring.carrier))
    (x : C(I^(Fin m), (cofibrantReplacement A).ring.carrier))
    (hx : ∀ s, (liftSet p b c).fst.toContinuousMap (β s) = x s) :
    ∃ G : C(I^(Fin m), (liftSet p b c).ring.carrier), (∀ s : Cube.boundary (Fin m), G s = β s) ∧
      ∀ t, (liftSet p b c).fst.toContinuousMap (G t) = x t := by
  obtain ⟨G, hG₁, hG₂, hG⟩ := hp.exists_lift_prod m n
    ⟨fun q => (evalAt q.2).toContinuousMap ((liftSet p b c).snd.toContinuousMap (β q.1)),
      continuous_evalAt.comp
        (f := fun q : Cube.boundary (Fin m) × (I^(Fin n)) =>
          ((liftSet p b c).snd.toContinuousMap (β q.1), q.2)) (by fun_prop)⟩
    ⟨fun q => (b q.2).toContinuousMap (x q.1), continuous_eval_comp b x⟩
    (fun s t => ((β s).2.2 t).trans (congrArg (b t).toContinuousMap (hx s)))
    ⟨fun q => (c q.2).toContinuousMap (x q.1), continuous_eval_comp c x⟩
    (fun s t => ((congrArg (c t).toContinuousMap (hx s)).symm.trans ((β s).2.1 t).symm))
    (fun s t => congrArg (fun f => f.toContinuousMap (x s)) (h t))
  refine ⟨⟨fun t => ⟨(x t, G.curry t), fun s => DFunLike.congr_fun hG (t, s), fun s => hG₂ t s⟩,
    Subproduct.continuous_of_coordinates x.continuous G.curry.continuous⟩, fun s => ?_,
    fun t => rfl⟩
  exact Subtype.ext (Prod.ext (hx s).symm (ContinuousMap.ext fun t => hG₁ s t))

/-- The set of lifts, as a filled ring. -/
theorem exists_liftRing (hp : HasCubeLifts p.toContinuousMap)
    (h : ∀ s : Cube.boundary (Fin n), c s = p.comp (b s)) :
    ∃ r : EInfinityRingSpace.Hom (cofibrantReplacement A).ring (liftSet p b c).ring,
      ∀ x, (liftSet p b c).fst.toContinuousMap (r.toContinuousMap x) = x := by
  choose G hG₁ hG₂ using @exists_lift_liftSet P A B B' p n b c hp h
  let Q := cofibrantReplacement A
  let π₀ : C((liftSet p b c).ring.carrier, Q.ring.carrier) := (liftSet p b c).fst.toContinuousMap
  let F : FilledRing A :=
    { ring := (liftSet p b c).ring
      proj := Q.proj.comp (liftSet p b c).fst
      fill := fun β a ha => G β (Q.fill (π₀.comp β) a ha)
        fun s => (Q.fill_boundary (π₀.comp β) a ha s).symm
      fill_boundary := fun β a ha s => hG₁ _ _ _ s
      proj_fill := fun β a ha t => (congrArg _ (hG₂ _ _ _ t)).trans (Q.proj_fill _ _ _ t) }
  let π : F ⟶ Q :=
    { hom := (liftSet p b c).fst
      proj_hom := fun _ => rfl
      hom_fill := fun β a ha t => hG₂ _ _ _ t }
  let r : Q ⟶ F := initial.to F
  exact ⟨r.hom, fun x => congrArg (fun g : Q ⟶ Q => g.hom.toContinuousMap x)
    (initial.hom_ext (r ≫ π) (𝟙 _))⟩

end

/-- A map of `E∞` ring spaces that lifts cubes also lifts cubes of maps from `Q A`. -/
theorem hasCubeLifts_postcomp {p : EInfinityRingSpace.Hom B B'}
    (hp : HasCubeLifts p.toContinuousMap) :
    HasCubeLifts (postcomp (cofibrantReplacement A).ring p) := by
  intro n b c h
  obtain ⟨r, hr⟩ := exists_liftRing (b := b) (c := c) hp h
  let g : EInfinityRingSpace.Hom (cofibrantReplacement A).ring (functions (I^(Fin n)) B) :=
    (liftSet p b c).snd.comp r
  have hc : Continuous fun q : (I^(Fin n)) × (cofibrantReplacement A).ring.carrier =>
      (evalAt q.1).toContinuousMap (g.toContinuousMap q.2) :=
    continuous_evalAt.comp (f := fun q : (I^(Fin n)) × (cofibrantReplacement A).ring.carrier =>
      (g.toContinuousMap q.2, q.1)) (by fun_prop)
  refine ⟨⟨fun t => (evalAt t).comp g, continuous_induced_rng.2
    (ContinuousMap.curry ⟨_, hc⟩).continuous⟩, fun s => ?_, ContinuousMap.ext fun t => ?_⟩
  · exact hom_ext fun x => ((r.toContinuousMap x).2.2 s).trans
      (congrArg (b s).toContinuousMap (hr x))
  · exact hom_ext fun x => ((r.toContinuousMap x).2.1 t).trans
      (congrArg (c t).toContinuousMap (hr x))

section

variable (w : EInfinityRingSpace.Hom B B')

/-- The pairs of a point of `B` and a path in `B'` that ends at its image. -/
def endPathSet : Subproduct B (functions I B') where
  set := {x | (evalAt (1 : I)).toContinuousMap x.2 = w.toContinuousMap x.1}
  add_mem o y := (congrArg _ (funext fun i => (y i).2)).trans (w.isHom_add o _).symm
  mul_mem o y := (congrArg _ (funext fun i => (y i).2)).trans (w.isHom_mul o _).symm

/-- The start of the path. -/
def endPathStart : EInfinityRingSpace.Hom (endPathSet w).ring B' :=
  (evalAt (0 : I)).comp (endPathSet w).snd

/-- A point with the constant path at its image. -/
def constantEndPath : EInfinityRingSpace.Hom B (endPathSet w).ring where
  toContinuousMap := ⟨fun b => ⟨(b, .const I (w.toContinuousMap b)), rfl⟩,
    Subproduct.continuous_of_coordinates continuous_id
      (ContinuousMap.continuous_const'.comp w.toContinuousMap.continuous)⟩
  isHom_add o y := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => w.isHom_add o y))
  isHom_mul o y := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => w.isHom_mul o y))

/-- For an equivalence `w`, the start of the path lifts cubes. -/
theorem hasCubeLifts_endPathStart (hw : IsPiBijective w.toContinuousMap) :
    HasCubeLifts (endPathStart w).toContinuousMap := by
  intro n b c h
  obtain ⟨L, hL, hpL⟩ := hasCubeLifts_endPathsStart hw n
    ⟨fun s => (⟨((endPathSet w).fst.toContinuousMap (b s),
      (endPathSet w).snd.toContinuousMap (b s)), (b s).2⟩ : EndPaths w.toContinuousMap),
      by fun_prop⟩ c h
  refine ⟨⟨fun t => ⟨(L t).1, (L t).2⟩, Subproduct.continuous_of_coordinates
    (continuous_fst.comp (continuous_subtype_val.comp L.continuous))
    (continuous_snd.comp (continuous_subtype_val.comp L.continuous))⟩, fun s => ?_, hpL⟩
  exact Subtype.ext (congrArg Subtype.val (hL s))

/-- The values of the path `t ↦ γ (max s t)`. -/
def shrunkPath : C((I × (endPathSet w).ring.carrier) × I, B'.carrier) :=
  ⟨fun q => (evalAt (max q.1.1 q.2)).toContinuousMap ((endPathSet w).snd.toContinuousMap q.1.2),
    continuous_evalAt.comp (f := fun q : (I × (endPathSet w).ring.carrier) × I =>
      ((endPathSet w).snd.toContinuousMap q.1.2, max q.1.1 q.2)) (by fun_prop)⟩

/-- The path `γ` is replaced by `t ↦ γ (max s t)`, which has the same end. -/
def shrinkPath (q : I × (endPathSet w).ring.carrier) : (endPathSet w).ring.carrier :=
  ⟨((endPathSet w).fst.toContinuousMap q.2, (shrunkPath w).curry q), by
    have : max q.1 1 = 1 := max_eq_right unitInterval.le_one'
    change (evalAt (max q.1 1)).toContinuousMap q.2.1.2 = w.toContinuousMap q.2.1.1
    rw [this]
    exact q.2.2⟩

/-- The shrunk path depends continuously on the path and the parameter. -/
theorem continuous_shrinkPath : Continuous (shrinkPath w) := by
  have h : Continuous fun q : I × (endPathSet w).ring.carrier =>
      (endPathSet w).fst.toContinuousMap q.2 := by fun_prop
  exact Subproduct.continuous_of_coordinates h (shrunkPath w).curry.continuous

/-- Shrinking the path is a map of `E∞` ring spaces. -/
def shrinkHom (s : I) : EInfinityRingSpace.Hom (endPathSet w).ring (endPathSet w).ring where
  toContinuousMap := ⟨fun x => shrinkPath w (s, x), (continuous_shrinkPath w).comp (by fun_prop)⟩
  isHom_add _ _ := rfl
  isHom_mul _ _ := rfl

/-- Shrinking the path is continuous on mapping spaces. -/
theorem continuous_shrinkHom_comp (A : EInfinityRingSpace P) :
    Continuous fun q : EInfinityRingSpace.Hom A (endPathSet w).ring × I =>
      (shrinkHom w q.2).comp q.1 := continuous_induced_rng.2 <| by
  have h : Continuous fun q : EInfinityRingSpace.Hom A (endPathSet w).ring × I =>
      (ContinuousMap.const A.carrier q.2).prodMk q.1.toContinuousMap :=
    ContinuousMap.continuous_prodMk_const.comp
      (f := fun q : EInfinityRingSpace.Hom A (endPathSet w).ring × I => (q.2, q.1.toContinuousMap))
      (continuous_snd.prodMk (continuous_induced_dom.comp continuous_fst))
  exact (ContinuousMap.continuous_postcomp ⟨_, continuous_shrinkPath w⟩).comp h

/-- At time `0` nothing is changed. -/
theorem shrinkHom_zero : shrinkHom w 0 = .id (endPathSet w).ring := by
  refine hom_ext fun x => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  have : max 0 t = t := max_eq_right unitInterval.nonneg'
  change (evalAt (max 0 t)).toContinuousMap _ = (evalAt t).toContinuousMap _
  rw [this]
  rfl

/-- At time `1` the path has become constant. -/
theorem shrinkHom_one : shrinkHom w 1 = (constantEndPath w).comp (endPathSet w).fst := by
  refine hom_ext fun x => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  have : max 1 t = 1 := max_eq_left unitInterval.le_one'
  change (evalAt (max 1 t)).toContinuousMap _ = _
  rw [this]
  exact x.2

/-- The points with constant paths are a deformation retract, also on mapping spaces. -/
theorem isPiBijective_postcomp_constantEndPath (A : EInfinityRingSpace P) :
    IsPiBijective (postcomp A (constantEndPath w)) :=
  bijective_of_deformation _ (postcomp A (endPathSet w).fst) (fun _ => rfl)
    ⟨_, continuous_shrinkHom_comp w A⟩ (fun f => congrArg (fun h => h.comp f) (shrinkHom_zero w))
    (fun f => congrArg (fun h => h.comp f) (shrinkHom_one w)) fun _ _ => rfl

end

/-- Maps from `Q A` to equivalent `E∞` ring spaces are weakly equivalent. -/
theorem isPiBijective_postcomp {w : EInfinityRingSpace.Hom B B'}
    (hw : IsPiBijective w.toContinuousMap) :
    IsPiBijective (postcomp (cofibrantReplacement A).ring w) :=
  isPiBijective_comp (isPiBijective_postcomp_constantEndPath w _)
    (isPiBijective_of_hasCubeLifts (hasCubeLifts_postcomp (hasCubeLifts_endPathStart w hw)))

end ComplementaryLemmas.EInfinityRing
