import Canon.AlgebraicTopology.KTheory.Equivariant.RealIdempotent
import Canon.RepresentationTheory.Pin2
import Canon.Topology.Equivariant.RepresentationSphere

/-!
# The representation spheres of Pin(2)

For natural numbers `a` and `b` the group Pin(2) acts on `ℍ^a × ℝ^b` as on the representation
`aH + bR̃`.  The representation sphere `S^{aH+bR̃}` is the one-point compactification.

* `ComplementaryLemmas.Pin2Sum a b` : the representation `aH + bR̃`.
* `ComplementaryLemmas.Pin2Sum.inclusion` : the inclusion of spheres `S^{aH+bR̃} ⊆ S^{cH+dR̃}`.
* `ComplementaryLemmas.Pin2Sum.smash` : the map `S^{aH+bR̃} × S^{cH+dR̃} → S^{(a+c)H+(b+d)R̃}`.
-/

noncomputable section

open Filter OnePoint Quaternion Set Topology

namespace ComplementaryLemmas

/-- The extension of a map `X × Y → Z` to the one-point compactifications; it sends the pairs with
a point at infinity to the point at infinity. -/
def onePointMap₂ {X Y Z : Type*} (f : X → Y → Z) (p : OnePoint X × OnePoint Y) : OnePoint Z :=
  Option.map₂ f p.1 p.2

theorem continuous_onePointMap₂ {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space X] [T2Space Y] {f : X → Y → Z}
    (hf : IsClosedEmbedding fun p : X × Y => f p.1 p.2) : Continuous (onePointMap₂ f) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have key (h : p.1 = ∞ ∨ p.2 = ∞) : Tendsto (onePointMap₂ f) (𝓝 p) (𝓝 ∞) := by
    refine le_nhds_infty.2 fun K _ hK => ?_
    have hc := hf.isCompact_preimage hK
    have h1 := hc.image continuous_fst
    have h2 := hc.image continuous_snd
    have hU : {q : OnePoint X × OnePoint Y | q.1 ∉ OnePoint.some '' (Prod.fst '' _) ∨
        q.2 ∉ OnePoint.some '' (Prod.snd '' _)} ∈ 𝓝 p :=
      (((isOpen_compl_image_coe.2 ⟨h1.isClosed, h1⟩).preimage continuous_fst).union
        ((isOpen_compl_image_coe.2 ⟨h2.isClosed, h2⟩).preimage continuous_snd)).mem_nhds
          (h.imp (fun h hm => infty_notMem_image_coe (h ▸ hm))
            fun h hm => infty_notMem_image_coe (h ▸ hm))
    refine mem_map.2 (mem_of_superset hU fun q hq => ?_)
    obtain ⟨_ | v, _ | w⟩ := q
    exacts [.inr rfl, .inr rfl, .inr rfl, .inl ⟨f v w, fun hm =>
      hq.elim (· ⟨v, ⟨(v, w), hm, rfl⟩, rfl⟩) (· ⟨w, ⟨(v, w), hm, rfl⟩, rfl⟩), rfl⟩]
  obtain ⟨_ | v, _ | w⟩ := p
  · exact key (.inl rfl)
  · exact key (.inl rfl)
  · exact key (.inr rfl)
  · have h := (isOpenEmbedding_coe (X := X)).prodMap (isOpenEmbedding_coe (X := Y))
    exact (h.continuousAt_iff (g := onePointMap₂ f) (x := (v, w))).1
      (continuous_coe.comp hf.continuous).continuousAt

/-- The representation `aH + bR̃` of Pin(2), on the space `ℍ^a × ℝ^b`. -/
def Pin2Sum (a b : ℕ) : Type := (Fin a → ℍ[ℝ]) × (Fin b → ℝ)

/-- The class in `RO(Pin(2))` of a continuous representation of Pin(2) by real matrices. -/
def matrixRepClass {n : ℕ} (ρ : pin2 →* Matrix (Fin n) (Fin n) ℝ) (hρ : Continuous ρ) :
    FDRep.realRepresentationRing pin2 :=
  FDRep.realRepresentationRing.ofRep (W := Fin n → ℝ)
    ((Matrix.toLinAlgEquiv' : _ ≃ₐ[ℝ] _).toRingEquiv.toMonoidHom.comp ρ)
    fun _ => hρ.matrix_mulVec continuous_const

namespace Pin2Sum

variable {a b c d : ℕ}

instance : TopologicalSpace (Pin2Sum a b) :=
  inferInstanceAs (TopologicalSpace ((Fin a → ℍ[ℝ]) × (Fin b → ℝ)))

instance : T2Space (Pin2Sum a b) :=
  inferInstanceAs (T2Space ((Fin a → ℍ[ℝ]) × (Fin b → ℝ)))

/-- The group acts on each coordinate of `ℍ^a` by `H` and on each coordinate of `ℝ^b` by `R̃`. -/
instance : MulAction pin2 (Pin2Sum a b) where
  smul g v := (fun m => pin2Quaternion g (v.1 m), fun m => pin2Sign g (v.2 m))
  one_smul v := Prod.ext (funext fun m => LinearMap.congr_fun (map_one pin2Quaternion) (v.1 m))
    (funext fun m => LinearMap.congr_fun (map_one pin2Sign) (v.2 m))
  mul_smul g h v := Prod.ext
    (funext fun m => LinearMap.congr_fun (map_mul pin2Quaternion g h) (v.1 m))
    (funext fun m => LinearMap.congr_fun (map_mul pin2Sign g h) (v.2 m))

/-- The inclusion of `aH + bR̃` in `cH + dR̃` as the first coordinates. -/
def extend (v : Pin2Sum a b) : Pin2Sum c d :=
  (fun m => if h : m < a then v.1 ⟨m, h⟩ else 0, fun m => if h : m < b then v.2 ⟨m, h⟩ else 0)

/-- The vector of `(a+c)H + (b+d)R̃` whose first and last coordinates are given. -/
def append (v : Pin2Sum a b) (w : Pin2Sum c d) : Pin2Sum (a + c) (b + d) :=
  (Fin.append v.1 w.1, Fin.append v.2 w.2)

theorem smul_extend (g : pin2) (v : Pin2Sum a b) :
    g • (extend v : Pin2Sum c d) = extend (g • v) := by
  refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
  · change pin2Quaternion g (if h : m < a then v.1 ⟨m, h⟩ else 0) =
      if h : m < a then pin2Quaternion g (v.1 ⟨m, h⟩) else 0
    split_ifs
    exacts [rfl, map_zero _]
  · change pin2Sign g (if h : m < b then v.2 ⟨m, h⟩ else 0) =
      if h : m < b then pin2Sign g (v.2 ⟨m, h⟩) else 0
    split_ifs
    exacts [rfl, map_zero _]

theorem smul_append (g : pin2) (v : Pin2Sum a b) (w : Pin2Sum c d) :
    g • append v w = append (g • v) (g • w) := by
  refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · exact (congrArg (pin2Quaternion g) (Fin.append_left v.1 w.1 m)).trans
        (Fin.append_left (g • v).1 (g • w).1 m).symm
    · exact (congrArg (pin2Quaternion g) (Fin.append_right v.1 w.1 m)).trans
        (Fin.append_right (g • v).1 (g • w).1 m).symm
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · exact (congrArg (pin2Sign g) (Fin.append_left v.2 w.2 m)).trans
        (Fin.append_left (g • v).2 (g • w).2 m).symm
    · exact (congrArg (pin2Sign g) (Fin.append_right v.2 w.2 m)).trans
        (Fin.append_right (g • v).2 (g • w).2 m).symm

theorem continuous_extend : Continuous (extend : Pin2Sum a b → Pin2Sum c d) := by
  refine .prodMk (continuous_pi fun m => ?_) (continuous_pi fun m => ?_)
  · split_ifs
    exacts [(continuous_apply _).comp continuous_fst, continuous_const]
  · split_ifs
    exacts [(continuous_apply _).comp continuous_snd, continuous_const]

theorem isClosedEmbedding_extend (h : a ≤ c) (h' : b ≤ d) :
    IsClosedEmbedding (extend : Pin2Sum a b → Pin2Sum c d) :=
  Function.LeftInverse.isClosedEmbedding
    (f := fun v : Pin2Sum c d => (v.1 ∘ Fin.castLE h, v.2 ∘ Fin.castLE h'))
    (fun _ => Prod.ext (funext fun m => dif_pos m.2) (funext fun m => dif_pos m.2))
    (.prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_fst)
      (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)) continuous_extend

theorem continuous_append :
    Continuous fun p : Pin2Sum a b × Pin2Sum c d => append p.1 p.2 :=
  ((Fin.appendHomeomorph a c).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))).prodMk ((Fin.appendHomeomorph b d).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

theorem isClosedEmbedding_append :
    IsClosedEmbedding fun p : Pin2Sum a b × Pin2Sum c d => append p.1 p.2 :=
  Function.LeftInverse.isClosedEmbedding
    (f := fun v : Pin2Sum (a + c) (b + d) =>
      (((v.1 ∘ Fin.castAdd c, v.2 ∘ Fin.castAdd d), (v.1 ∘ Fin.natAdd a, v.2 ∘ Fin.natAdd b)) :
        Pin2Sum a b × Pin2Sum c d))
    (fun p => Prod.ext (Prod.ext (funext fun m => Fin.append_left p.1.1 p.2.1 m)
      (funext fun m => Fin.append_left p.1.2 p.2.2 m))
      (Prod.ext (funext fun m => Fin.append_right p.1.1 p.2.1 m)
        (funext fun m => Fin.append_right p.1.2 p.2.2 m)))
    (.prodMk (.prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_fst)
      (continuous_pi fun _ => (continuous_apply _).comp continuous_snd))
      (.prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_fst)
        (continuous_pi fun _ => (continuous_apply _).comp continuous_snd))) continuous_append

/-- The inclusion of representation spheres `S^{aH+bR̃} ⊆ S^{cH+dR̃}` for `a ≤ c` and `b ≤ d`. -/
def inclusion (a b c d : ℕ) :
    RepresentationSphere (Pin2Sum a b) →[pin2] RepresentationSphere (Pin2Sum c d) where
  toFun := OnePoint.map extend
  map_smul' g s := by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (smul_extend g v).symm

theorem continuous_inclusion (h : a ≤ c) (h' : b ≤ d) : Continuous (inclusion a b c d) :=
  OnePoint.continuous_map continuous_extend (by
    rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
    exact (isClosedEmbedding_extend h h').tendsto_cocompact)

/-- The map `S^{aH+bR̃} × S^{cH+dR̃} → S^{(a+c)H+(b+d)R̃}` that collapses the pairs with a point at
infinity to the point at infinity. -/
def smash (a b c d : ℕ) : RepresentationSphere (Pin2Sum a b) × RepresentationSphere (Pin2Sum c d)
    →[pin2] RepresentationSphere (Pin2Sum (a + c) (b + d)) where
  toFun := onePointMap₂ append
  map_smul' g p := by
    obtain ⟨_ | v, _ | w⟩ := p
    exacts [rfl, rfl, rfl, congrArg OnePoint.some (smul_append g v w).symm]

theorem continuous_smash : Continuous (smash a b c d) :=
  continuous_onePointMap₂ isClosedEmbedding_append

/-- The base point `∞` of the sphere `S^{aH+bR̃}`, which Pin(2) fixes. -/
def infty (a b : ℕ) : MulAction.fixedPoints pin2 (RepresentationSphere (Pin2Sum a b)) :=
  ⟨RepresentationSphere.base, fun _ => rfl⟩

/-- The origin of `aH + bR̃` as a point of the sphere `S^{aH+bR̃}`, which Pin(2) fixes. -/
def origin (a b : ℕ) : MulAction.fixedPoints pin2 (RepresentationSphere (Pin2Sum a b)) :=
  ⟨RepresentationSphere.of (0, 0), fun g => congrArg OnePoint.some
    (Prod.ext (funext fun _ => map_zero (pin2Quaternion g))
      (funext fun _ => map_zero (pin2Sign g)))⟩

end Pin2Sum

end ComplementaryLemmas
