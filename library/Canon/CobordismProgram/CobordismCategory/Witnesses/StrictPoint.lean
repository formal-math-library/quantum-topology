import Canon.CobordismProgram.CobordismCategory.Witnesses.TopologicalString
import Canon.Lemmas.Checks.CobordismProgram.Objects
import Canon.Lemmas.CobordismProgram.LongManifold.Extension
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Lemmas.StableMappingClass.HomSpaces.SlabCharts

/-!
# The points of the nerve that come from the topological cobordism category

Let a string of morphisms without parameters have increasing times and structures that send each
tangent vector to itself. Then it comes from a string of the topological cobordism category: each
object is a closed manifold with a strict lift of its stabilised Gauss map, and each morphism is a
compact manifold with boundary with a strict lift.

## Main definitions

* `CobordismProgram.StrictLift.IsStrict G`: the structure with graph `G` keeps tangent vectors.
* `CobordismProgram.StrictLift.IsStrictString x`: all structures of the string `x` do.

## Main results

* `CobordismProgram.StrictLift.isMorphism_of_isStrict`
* `CobordismProgram.StrictLift.mem_range_string_iff`
-/

open CategoryTheory Bundle HigherBord Manifold Set Topology Function
open CobordismProgram.LongManifold
open scoped ContDiff

noncomputable section

namespace CobordismProgram.StrictLift

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- The structure with graph `G` sends each tangent vector to itself. -/
def IsStrict (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 0)) : Prop :=
  ∀ z ∈ G, ⇑(TangentialFibre.vec z.2.snd) = timeFirst z.1.2

/-- The zero vector at a point of `ℝ^∞`, with its image at `x`. -/
def zeroAt (q : (ℕ →₀ ℝ) × X) : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 0 :=
  (((fun n => q.1 (n + 1), fun _ => q.1 0, ExtSimplex.vertex 0), (0, 0)), ⟨q.2, 0⟩)

/-- The points of a graph with their images in `X`. -/
def points (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 0)) :
    Set ((ℕ →₀ ℝ) × X) :=
  zeroAt ⁻¹' G

/-! ### Families without parameters -/

variable {r : ℕ} {M : Set (Total r 1 0)}
  {f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}

/-- A family without parameters, as a subset of `ℝ^r × ℝ`. -/
def member (M : Set (Total r 1 0)) : Set ((Fin r → ℝ) × (Fin 1 → ℝ)) :=
  {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ M}

/-- The image in `X` of a point of a family with a bundle map. -/
def baseMap (f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ))
    (y : member M) : X :=
  (f ⟨((y.1.1, y.1.2, ExtSimplex.vertex 0), 0), y.2, Submodule.zero_mem _⟩).proj

theorem continuous_baseMap (hf : Continuous f) : Continuous (baseMap f) :=
  (continuous_fst.comp (continuous_induced_dom (f := TangentialFibre.incl))).comp
    (hf.comp (Continuous.subtype_mk (((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const)).prodMk
        continuous_const) _))

/-- The value of a bundle map at a zero vector. -/
theorem apply_zero (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f) (y : member M) :
    f ⟨((y.1.1, y.1.2, ExtSimplex.vertex 0), 0), y.2, Submodule.zero_mem _⟩ = ⟨baseMap f y, 0⟩ := by
  obtain ⟨b, L, hL⟩ := hf.2 ⟨(y.1.1, y.1.2, ExtSimplex.vertex 0), y.2⟩
  have h : f ⟨((y.1.1, y.1.2, ExtSimplex.vertex 0), 0), y.2, Submodule.zero_mem _⟩ = ⟨b, 0⟩ :=
    (hL 0).trans (congrArg (TotalSpace.mk b) (map_zero L))
  exact h.trans (congrArg (fun c => (⟨c, 0⟩ : TotalSpace _ _)) (congrArg TotalSpace.proj h).symm)

/-- The points of the graph of a bundle map. -/
theorem mem_points_bundleGraph (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f)
    {q : (ℕ →₀ ℝ) × X} : q ∈ points (bundleGraph f) ↔
      ∃ y : member M, GMTW.ambient r ((place r).symm y.1) = q.1 ∧ baseMap f y = q.2 := by
  have hz : extendZero r 0 = 0 := funext fun n => by simp [extendZero]
  have hp : ∀ y : (Fin r → ℝ) × (Fin 1 → ℝ), ⇑(GMTW.ambient r ((place r).symm y)) =
      timeFirst (extendZero r y.1, y.2) := fun y => by
    rw [coe_ambient, ContinuousLinearEquiv.apply_symm_apply]
  have hq : ⇑q.1 = timeFirst (fun n => q.1 (n + 1), fun _ => q.1 0) :=
    funext fun n => by cases n <;> rfl
  constructor
  · rintro ⟨⟨⟨x, v⟩, hx, hv⟩, h⟩
    have h1 : x.toInf = (fun n => q.1 (n + 1), fun _ => q.1 0, ExtSimplex.vertex 0) :=
      congrArg (fun z => z.1.1) h
    obtain rfl : v = 0 := Prod.ext (extendZero_injective r ((congrArg (fun z => z.1.2.1) h).trans
      hz.symm)) (congrArg (fun z => z.1.2.2) h :)
    obtain ⟨x1, x2, s⟩ := x
    obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    refine ⟨⟨(x1, x2), hx⟩, DFunLike.coe_injective ((hp _).trans (Eq.trans ?_ hq.symm)),
      congrArg (fun z => z.2.proj) h⟩
    exact congrArg timeFirst (Prod.ext (congrArg Prod.fst h1 :) (congrArg (fun y => y.2.1) h1 :))
  · rintro ⟨y, h1, h2⟩
    have h3 := timeFirst_injective ((hp y.1).symm.trans ((congrArg _ h1).trans hq))
    refine ⟨⟨((y.1.1, y.1.2, ExtSimplex.vertex 0), 0), y.2, Submodule.zero_mem _⟩,
      Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst h3 :) (Prod.ext (congrArg Prod.snd h3 :) rfl))
        (Prod.ext hz rfl)) ((apply_zero hf y).trans ?_)⟩
    exact congrArg (fun c => (⟨c, 0⟩ : TotalSpace _ _)) h2

/-- A strict structure is the lift of its points. -/
theorem liftGraph_points {Ω : Set ((Fin 1 → ℝ) × ExtSimplex 0)}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 0)}
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G)
    (hs : IsStrict G) : liftGraph θ (points G) = G := by
  obtain ⟨r, M, f, -, hf, rfl⟩ := hG.exists_isFamily_zero
  have hp : ∀ y : (Fin r → ℝ) × (Fin 1 → ℝ), ⇑(GMTW.ambient r ((place r).symm y)) =
      timeFirst (extendZero r y.1, y.2) := fun y => by
    rw [coe_ambient, ContinuousLinearEquiv.apply_symm_apply]
  ext z
  constructor
  · rintro ⟨⟨p, hq, hpz⟩, hv⟩
    obtain ⟨y, h1, h2⟩ := (mem_points_bundleGraph hf).1 hq
    obtain ⟨b, L, hL⟩ := hf.2 ⟨(y.1.1, y.1.2, ExtSimplex.vertex 0), y.2⟩
    obtain rfl : b = z.2.proj := (congrArg TotalSpace.proj (hL 0)).symm.trans h2
    let v := L.symm z.2.snd
    have h3 : f ⟨((y.1.1, y.1.2, ExtSimplex.vertex 0), v.1), y.2, v.2⟩ = z.2 :=
      (hL v).trans (congrArg (TotalSpace.mk _) (L.apply_symm_apply _))
    have h4 := (hs _ ⟨⟨((y.1.1, y.1.2, ExtSimplex.vertex 0), v.1), y.2, v.2⟩, rfl⟩).symm.trans
      ((congrArg (fun q => ⇑(TangentialFibre.vec q.snd)) h3).trans hv)
    have h5 := timeFirst_injective ((hp y.1).symm.trans ((congrArg _ h1).trans hpz))
    exact ⟨⟨((y.1.1, y.1.2, ExtSimplex.vertex 0), v.1), y.2, v.2⟩, Prod.ext (Prod.ext (Prod.ext
      (congrArg Prod.fst h5 :) (Prod.ext (congrArg Prod.snd h5 :) (Subsingleton.elim _ _)))
        (timeFirst_injective h4)) h3⟩
  · rintro ⟨⟨⟨⟨x1, x2, s⟩, v⟩, hx, hv⟩, rfl⟩
    obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    obtain ⟨b, L, hL⟩ := hf.2 ⟨_, hx⟩
    exact ⟨⟨_, (mem_points_bundleGraph hf).2 ⟨⟨(x1, x2), hx⟩, rfl, (congrArg TotalSpace.proj
      (hL 0)).trans (congrArg TotalSpace.proj (hL ⟨v, hv⟩)).symm⟩, hp _⟩, hs _ ⟨_, rfl⟩⟩

/-- A family without parameters is a submanifold. -/
theorem isSubmanifold_member {Ω : Set ((Fin 1 → ℝ) × ExtSimplex 0)} (hM : IsFamily d Ω M) :
    IsSubmanifold d (member M) := fun y hy => by
  have hM' : M = {x | (x.1, x.2.1) ∈ member M} := Set.ext fun x => by
    change x ∈ M ↔ (x.1, x.2.1, ExtSimplex.vertex 0) ∈ M
    rw [← ExtSimplex.eq_vertex_zero x.2.2]
  have h := (hM.submersion _ hy).mono (0 : (Fin (0 + 1) → ℝ) →ₗ[ℝ] ℝ) (T' := ⊥)
    (fun w' hw' => ⟨0, Submodule.zero_mem _, ((Submodule.mem_bot ℝ).1 hw').symm ▸ rfl⟩)
    (fun _ _ => Submodule.zero_mem _)
  have hcomp : (0 : (Fin (0 + 1) → ℝ) →ₗ[ℝ] ℝ).comp (simplexProj r 1 0) =
      (0 : (Fin r → ℝ) × (Fin 1 → ℝ) →ₗ[ℝ] ℝ).comp
        (Ambient.toBase r 1 : Ambient r 1 0 →ₗ[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ)) :=
    LinearMap.ext fun e => rfl
  rw [hcomp, hM'] at h
  obtain ⟨-, c, F, hc, hF, -⟩ := IsSubmersiveOnAt.of_toAmbient_zero
    (x := (y.1, y.2, ExtSimplex.vertex 0)) hy h
  exact ⟨c, F, by omega, hF⟩

/-- Tangent vectors of a member are vertical. -/
theorem mem_verticalSpace_of_member (hN : IsSubmanifold d (member M))
    {y v : (Fin r → ℝ) × (Fin 1 → ℝ)} (hy : y ∈ member M) (hv : v ∈ tangentSpace (member M) y) :
    v ∈ verticalSpace M (y.1, y.2, ExtSimplex.vertex 0) := by
  obtain ⟨c, F, -, hF⟩ := hN y hy
  rw [tangentSpace_eq_ker hF hy] at hv
  obtain ⟨γ, hγ, h0, hm⟩ := hF.exists_curve hy (by simpa using hv)
  rw [mem_verticalSpace_iff]
  refine mem_tangentSpace_of_hasDerivAt (hγ.fst.prodMk (hγ.snd.prodMk
    (hasDerivAt_const (0 : ℝ) (ExtSimplex.vertex (0 : Fin 1)).1))) ?_ ?_
  · rw [h0]
    rfl
  · filter_upwards [hm] with t ht
    exact ⟨_, ht, rfl⟩

/-- The vertical vectors of a family without parameters are its tangent vectors. -/
theorem verticalSpace_eq {Ω : Set ((Fin 1 → ℝ) × ExtSimplex 0)} (hM : IsFamily d Ω M)
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f) (y : member M) :
    verticalSpace M (y.1.1, y.1.2, ExtSimplex.vertex 0) = tangentSpace (member M) y.1 := by
  have hN := isSubmanifold_member hM
  obtain ⟨b, L, -⟩ := hf.2 ⟨(y.1.1, y.1.2, ExtSimplex.vertex 0), y.2⟩
  refine (Submodule.eq_of_le_of_finrank_eq (fun v hv => mem_verticalSpace_of_member hN y.2 hv)
    ((finrank_tangentSpace hN y.2).trans ?_)).symm
  exact (TangentialFibre.finrank_eq b).symm.trans L.finrank_eq.symm

/-- The plane that a strict structure gives at a point is the tangent space. -/
theorem plane_eq_map_tangentSpace {Ω : Set ((Fin 1 → ℝ) × ExtSimplex 0)} (hM : IsFamily d Ω M)
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f) (hs : IsStrict (bundleGraph f))
    (y : member M) : (θ (baseMap f y)).1 =
      (tangentSpace (member M) y.1).map ((GMTW.ambient r).comp (place r).symm.toLinearMap) := by
  obtain ⟨b, L, hL⟩ := hf.2 ⟨(y.1.1, y.1.2, ExtSimplex.vertex 0), y.2⟩
  have hv : ∀ v, TangentialFibre.vec (L v) = GMTW.ambient r ((place r).symm v.1) := fun v =>
    DFunLike.coe_injective (((congrArg (fun q => ⇑(TangentialFibre.vec q.snd)) (hL v)).symm.trans
      (hs _ ⟨⟨(_, v.1), y.2, v.2⟩, rfl⟩)).trans (by
        rw [coe_ambient, ContinuousLinearEquiv.apply_symm_apply]))
  rw [← verticalSpace_eq hM hf]
  refine (congrArg (fun c => (θ c).1) (congrArg TotalSpace.proj (hL 0))).trans
    (Submodule.ext fun w => ⟨fun hw => ?_, ?_⟩)
  · obtain ⟨v, hvw⟩ := L.surjective ⟨w, hw⟩
    exact ⟨v.1, v.2, (hv v).symm.trans (congrArg TangentialFibre.vec hvw)⟩
  · rintro ⟨v, hv', rfl⟩
    exact hv ⟨v, hv'⟩ ▸ TangentialFibre.vec_mem (L ⟨v, hv'⟩)

/-! ### Objects -/

/-- An object with a strict structure is an object of the topological cobordism category. -/
theorem isObject_of_isStrict [NeZero d]
    {A : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0} (hs : IsStrict A.cylinder)
    (a : ℝ) : GMTW.IsObject θ (a, GMTW.restrict (points A.cylinder) a a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨r, M, f, hM, hc, ⟨hfc, hf⟩, hA⟩ := Checks.exists_eq_cylinderGraph A
  obtain ⟨cs, hman, hsm, hinj, htan, -⟩ := exists_chartedSpace_of_isSubmanifold
    (d := m) (ι := (Subtype.val : M → Fin r → ℝ)) IsEmbedding.subtypeVal (by simpa using hM)
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  let T : (Fin r → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm
  have he : ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ fun x : M => T x.1 :=
    T.contDiff.contMDiff.comp hsm
  have hder : ∀ (x : M) u, mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (fun x : M => T x.1) x u =
      T (mfderiv (𝓡 m) 𝓘(ℝ, Fin r → ℝ) (Subtype.val : M → Fin r → ℝ) x u) := fun x u =>
    DFunLike.congr_fun (T.toContinuousLinearMap.hasMFDerivAt.comp x
      ((hsm x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv u
  have hemb : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ fun x : M => T x.1 :=
    isSmoothEmbedding_of_injective_mfderiv (by simp) he (T.injective.comp Subtype.val_injective)
      fun x u v h => hinj x (T.injective ((hder x u).symm.trans (h.trans (hder x v))))
  let g : C(M, X) := ⟨fun x => (f ⟨(x.1, 0, 0), x.2, Submodule.zero_mem _⟩).proj,
    (continuous_fst.comp (continuous_induced_dom (f := TangentialFibre.incl))).comp
      (hfc.comp (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _))⟩
  refine ⟨r, M, inferInstance, cs, hman, inferInstance, ⟨⟨a, ⟨⟨fun x => T x.1, he⟩, hemb⟩, g⟩,
    fun x => ?_⟩, ?_⟩
  · obtain ⟨b, L, hL⟩ := hf x.1 x.2
    have hb : (f ⟨(x.1, 0, 0), x.2, Submodule.zero_mem _⟩).proj = b :=
      congrArg TotalSpace.proj (hL (0, 0))
    have hvec : ∀ w : tangentSpace M x.1 × ℝ,
        TangentialFibre.vec (L w) = GMTW.ambient r (T w.1.1, w.2) := fun w => by
      have h1 := hs (((extendZero r x.1, 0, ExtSimplex.vertex 0), (extendZero r w.1.1,
        fun _ => w.2)), f ⟨(x.1, w.1, w.2), x.2, w.1.2⟩) (hA ▸ ⟨_, rfl, rfl, rfl⟩)
      have h2 := (congrArg (fun q => ⇑(TangentialFibre.vec q.snd)) (hL w)).symm.trans h1
      exact DFunLike.coe_injective (h2.trans (coe_ambient (T w.1.1, w.2)).symm)
    have hT : ∀ v, v ∈ tangentSpace M x.1 ↔
        ∃ u, mfderiv (𝓡 m) 𝓘(ℝ, Fin r → ℝ) (Subtype.val : M → Fin r → ℝ) x u = v := fun v => by
      rw [← htan, Subtype.range_val]
    refine (congrArg (fun c => (θ c).1) hb).trans (le_antisymm (fun v hv => ?_) (sup_le ?_ ?_))
    · obtain ⟨w, hw⟩ := L.surjective ⟨v, hv⟩
      obtain ⟨u, hu⟩ := (hT _).1 w.1.2
      have h1 : v = w.2 • Finsupp.single 0 1 + GMTW.ambient r (T w.1.1, 0) := by
        refine (congrArg TangentialFibre.vec hw).symm.trans ((hvec w).trans ?_)
        simp [GMTW.ambient, add_comm]
      rw [h1]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        ⟨_, ⟨u, rfl⟩, congrArg (fun v => GMTW.ambient r (v, 0)) ((hder x u).trans (congrArg T hu))⟩
    · refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
      have h1 := (hvec (0, 1)) ▸ TangentialFibre.vec_mem (L (0, 1))
      simpa [GMTW.ambient] using h1
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      let w : tangentSpace M x.1 × ℝ := (⟨_, (hT _).2 ⟨u, rfl⟩⟩, 0)
      exact (congrArg (fun v => GMTW.ambient r (v, 0)) (hder x u)) ▸
        hvec w ▸ TangentialFibre.vec_mem (L w)
  · have hz : extendZero r 0 = 0 := funext fun n => by simp [extendZero]
    have hpt : ∀ q : (ℕ →₀ ℝ) × X, q ∈ points A.cylinder ↔
        ∃ x : M, (fun n => q.1 (n + 1)) = extendZero r x.1 ∧ g x = q.2 := fun q => by
      rw [points, hA]
      constructor
      · rintro ⟨⟨⟨x, w, t⟩, hx, hw⟩, h1, h2, h3⟩
        obtain rfl : 0 = w := extendZero_injective r (hz.trans (congrArg Prod.fst h2 :))
        obtain rfl : 0 = t := congrFun (congrArg Prod.snd h2) 0
        exact ⟨⟨x, hx⟩, h1, (congrArg TotalSpace.proj h3).symm⟩
      · rintro ⟨x, h1, h2⟩
        refine ⟨⟨(x.1, 0, 0), x.2, Submodule.zero_mem _⟩, h1, Prod.ext hz.symm rfl, ?_⟩
        obtain ⟨b, L, hL⟩ := hf x.1 x.2
        refine Eq.trans ?_ (hL 0).symm
        rw [map_zero]
        exact congrArg (fun c => (⟨c, 0⟩ : TotalSpace _ _))
          (h2.symm.trans (congrArg TotalSpace.proj (hL 0)))
    refine Prod.ext rfl (Set.ext fun q => ⟨?_, ?_⟩)
    · rintro ⟨x, rfl⟩
      exact ⟨(hpt _).2 ⟨x, funext fun n => congrFun (coe_ambient (T x.1, a)) (n + 1), rfl⟩,
        (ambient_zero (T x.1, a)).ge, (ambient_zero (T x.1, a)).le⟩
    · rintro ⟨hq, ht⟩
      obtain ⟨x, h1, h2⟩ := (hpt q).1 hq
      refine ⟨x, Prod.ext (DFunLike.coe_injective ((coe_ambient (T x.1, a)).trans
        (funext fun n => ?_))) h2⟩
      cases n with
      | zero => exact le_antisymm ht.1 ht.2
      | succ n => exact (congrFun h1 n).symm

/-- An object with a strict structure comes from the topological cobordism category. -/
theorem object_isObject_of_isStrict [NeZero d]
    {A : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0} (hs : IsStrict A.cylinder) :
    object (isObject_of_isStrict hs (A.time (ExtSimplex.vertex 0))) = A := by
  refine CobObj.ext (funext fun s => congrArg A.time (Subsingleton.elim _ _))
    (Eq.trans (congrArg (liftGraph θ) (Set.ext fun q => ?_)) (liftGraph_points A.isFamily hs))
  rw [mem_cylinderOf_restrict]
  refine Iff.trans (Iff.of_eq (congrArg (· ∈ A.cylinder) ?_))
    (mem_iff_setTime_mem A.translate_mem (A.time (ExtSimplex.vertex 0)) (zeroAt q)).symm
  simp [zeroAt, setTime]

/-! ### Morphisms -/

/-- The differential of the inclusion of a part of a submanifold has the tangent space as its
range. -/
theorem range_mfderiv_val {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NeZero d] {K N : Set V} [ChartedSpace (EuclideanHalfSpace d) K]
    (hs : ContMDiff (𝓡∂ d) 𝓘(ℝ, V) ∞ (Subtype.val : K → V))
    (hi : ∀ x : K, Injective (mfderiv (𝓡∂ d) 𝓘(ℝ, V) (Subtype.val : K → V) x))
    (hN : IsSubmanifold d N) (hKN : K ⊆ N) (x : K) :
    (mfderiv (𝓡∂ d) 𝓘(ℝ, V) (Subtype.val : K → V) x).toLinearMap.range = tangentSpace N x.1 := by
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] V := mfderiv (𝓡∂ d) 𝓘(ℝ, V) (Subtype.val : K → V) x
  have h1 : D.toLinearMap.range ≤ tangentSpace N x.1 := by
    rintro _ ⟨v, rfl⟩
    refine mem_tangentSpace_iff.2 fun c F ⟨hF, _, U, hU, hxU, hNU⟩ => ?_
    have h0 : F ∘ Subtype.val =ᶠ[𝓝 x] fun _ : K => 0 := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)]
        with y hy
      exact (hNU.subset ⟨hKN y.2, hy⟩).1
    have h1 := h0.mfderiv_eq (I := 𝓡∂ d) (I' := 𝓘(ℝ, Fin c → ℝ))
    rw [mfderiv_const, mfderiv_comp x (hF.contMDiff.mdifferentiable (by simp) _)
      (hs.mdifferentiable (by simp) x), mfderiv_eq_fderiv] at h1
    exact DFunLike.congr_fun h1 v
  have h2 := Submodule.eq_of_le_of_finrank_eq h1 ((LinearMap.finrank_range_of_inj (hi x)).trans
    (finrank_euclideanSpace_fin.trans (finrank_tangentSpace hN (hKN x.2)).symm))
  exact h2

theorem place_symm_snd (y : (Fin r → ℝ) × (Fin 1 → ℝ)) : ((place r).symm y).2 = y.2 0 := by
  rw [← place_snd _ 0, ContinuousLinearEquiv.apply_symm_apply]

/-- Changing the time of a zero vector. -/
theorem setTime_zeroAt (c : ℝ) (q : (ℕ →₀ ℝ) × X) :
    setTime c (zeroAt (θ := θ) q) = zeroAt (q.1.update 0 c, q.2) := by
  simp [zeroAt, setTime]

/-- The part of a family between two times. -/
def slab (M : Set (Total r 1 0)) (a b : ℝ) : Set ((Fin r → ℝ) × (Fin 1 → ℝ)) :=
  {y | y ∈ member M ∧ y.2 0 ∈ Icc a b}

theorem compactSpace_slab (hM : IsFamily d univ M) (a b : ℝ) : CompactSpace (slab M a b) :=
  isCompact_iff_compactSpace.1 <| by
    convert (hM.isCompact_inter ((univ.pi fun _ => Icc a b) ×ˢ univ) (subset_univ _)
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod subsingleton_univ.isCompact)).image
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) using 1
    ext y
    constructor
    · exact fun hy => ⟨(y.1, y.2, ExtSimplex.vertex 0), ⟨hy.1, fun i _ =>
        Subsingleton.elim 0 i ▸ hy.2, trivial⟩, rfl⟩
    · rintro ⟨⟨x1, x2, s⟩, ⟨hx, hx', -⟩, rfl⟩
      obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
      exact ⟨hx, hx' 0 trivial⟩

/-- The part between two cuts near which a family is a cylinder is a manifold whose boundary lies
over the cuts. -/
theorem exists_chartedSpace_slab [NeZero d] {a b : ℝ} (hab : a < b) (hM : IsFamily d univ M)
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f)
    (ha : IsCylindricalAt (bundleGraph f) fun _ => a)
    (hb : IsCylindricalAt (bundleGraph f) fun _ => b) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace d) (slab M a b), IsManifold (𝓡∂ d) ∞ (slab M a b) ∧
      ContMDiff (𝓡∂ d) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ (Subtype.val : slab M a b → _) ∧
      (∀ y, Injective (mfderiv (𝓡∂ d) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ))
        (Subtype.val : slab M a b → _) y)) ∧
      ∀ y : slab M a b, y ∈ (𝓡∂ d).boundary (slab M a b) ↔ (y.1.2 0 = a ∨ y.1.2 0 = b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let H : ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  have hc := StableMappingClass.HomSpaces.exists_domainChart_slab (m := m) (K := slab M a b)
    (N := member M) (H := H) hab (fun y => Iff.rfl) (fun y hy => isSubmanifold_member hM y hy.1)
      fun y hy h => by
        refine ⟨(0, 1), ?_, rfl⟩
        rw [← verticalSpace_eq hM hf ⟨y, hy.1⟩]
        rcases h with h | h
        exacts [upright_mem_verticalSpace ha hy.1 h, upright_mem_verticalSpace hb hy.1 h]
  exact ⟨DomainChart.chartedSpace fun x => (hc x).imp fun _ h => h.1, DomainChart.isManifold _,
    DomainChart.contMDiff_val _, DomainChart.injective_mfderiv_val _, fun y => Set.ext_iff.1
      (StableMappingClass.HomSpaces.boundary_eq_of_slabChart (fun y hy => hy.2) hc) y⟩

/-- Between two cuts near which it is a cylinder, a family is a product near its ends once its times
are scaled to the unit interval. -/
theorem exists_isCollared {a b : ℝ} (hab : a < b)
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 0)}
    (ha : IsCylindricalAt G fun _ => a) (hb : IsCylindricalAt G fun _ => b) (r : ℕ) :
    ∃ ε > 0, GMTW.IsCollared ε {q : (EuclideanSpace ℝ (Fin r) × ℝ) × X |
      q.1.2 ∈ Icc (0 : ℝ) 1 ∧ (GMTW.ambient r (q.1.1, a + (b - a) * q.1.2), q.2) ∈ points G} := by
  obtain ⟨εa, -, hεa, hca⟩ := ha
  obtain ⟨εb, -, hεb, hcb⟩ := hb
  have h0 : 0 < b - a := sub_pos.2 hab
  have key : ∀ v z (t c : ℝ), setTime c (zeroAt (θ := θ) (GMTW.ambient r (v, t), z)) =
      zeroAt (GMTW.ambient r (v, c), z) := fun v z t c => by
    rw [setTime_zeroAt, update_ambient]
  have htime : ∀ v z (t : ℝ), graphTime (zeroAt (θ := θ) (GMTW.ambient r (v, t), z)) = t :=
    fun v z t => ambient_zero _
  let v₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  refine ⟨min (min (εa v₀) (εb v₀) / (b - a)) 1, lt_min (div_pos (lt_min (hεa _) (hεb _)) h0)
    one_pos, fun v z s hs0 hs1 => ?_⟩
  have h1 : s < 1 := hs1.trans_le (min_le_right _ _)
  have h2 : (b - a) * s < min (εa v₀) (εb v₀) := by
    rw [mul_comm, ← lt_div_iff₀ h0]
    exact hs1.trans_le (min_le_left _ _)
  refine ⟨and_congr (iff_of_true ⟨hs0, h1.le⟩ (by simp)) ?_,
    and_congr (iff_of_true ⟨by linarith, by linarith⟩ (by simp)) ?_⟩
  · refine (hca (zeroAt (GMTW.ambient r (v, a + (b - a) * s), z)) ?_).trans (Iff.of_eq ?_)
    · rw [htime, add_sub_cancel_left, abs_of_nonneg (mul_nonneg h0.le hs0)]
      exact h2.trans_le (min_le_left _ _)
    · rw [key, mul_zero, add_zero]
      rfl
  · refine (hcb (zeroAt (GMTW.ambient r (v, a + (b - a) * (1 - s)), z)) ?_).trans (Iff.of_eq ?_)
    · rw [htime, show a + (b - a) * (1 - s) - b = -((b - a) * s) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg h0.le hs0)]
      exact h2.trans_le (min_le_right _ _)
    · rw [key, mul_one, add_sub_cancel]
      rfl

/-- The part of a strict family between two cuts near which it is a cylinder is a morphism. -/
theorem isMorphism_of_isStrict [NeZero d] {a b : ℝ} (hab : a < b)
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 0)}
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d univ G)
    (hs : IsStrict G) (ha : IsCylindricalAt G fun _ => a) (hb : IsCylindricalAt G fun _ => b) :
    GMTW.IsMorphism θ ((a, b), GMTW.restrict (points G) a b) := by
  obtain ⟨r, M, f, hM, hf, rfl⟩ := hG.exists_isFamily_zero
  obtain ⟨cs, hman, hsm, hinj, hbd⟩ := exists_chartedSpace_slab hab hM hf ha hb
  obtain ⟨ε, hε, hcol⟩ := exists_isCollared hab ha hb r
  have hN := isSubmanifold_member hM
  have hran := range_mfderiv_val hsm hinj hN fun y hy => hy.1
  have h0 : 0 < b - a := sub_pos.2 hab
  let S : ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin r) × ℝ :=
    ((ContinuousLinearMap.id ℝ _).prodMap ((b - a)⁻¹ • ContinuousLinearMap.id ℝ ℝ)).comp
      (place r).symm.toContinuousLinearMap
  let e : slab M a b → EuclideanSpace ℝ (Fin r) × ℝ := fun y => S y.1 + (0, -((b - a)⁻¹ * a))
  have hpe : ∀ y : slab M a b, ((e y).1, a + (b - a) * (e y).2) = (place r).symm y.1 := fun y => by
    refine Prod.ext (add_zero _) ?_
    have h1 : (e y).2 = (b - a)⁻¹ * ((place r).symm y.1).2 + -((b - a)⁻¹ * a) := rfl
    simp only [h1]
    field_simp
    ring
  have htime : ∀ y : slab M a b, a + (b - a) * (e y).2 = y.1.2 0 := fun y =>
    (congrArg Prod.snd (hpe y)).trans (place_symm_snd y.1)
  have he : ContMDiff (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin r) × ℝ) ∞ e :=
    (S.contMDiff.comp hsm).add contMDiff_const
  have hder : ∀ (y : slab M a b) u, mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin r) × ℝ) e y u =
      S (mfderiv (𝓡∂ d) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) (Subtype.val : slab M a b → _) y u) :=
    fun y u => DFunLike.congr_fun ((S.hasFDerivAt.add_const _).hasMFDerivAt.comp y
      ((hsm y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv u
  have hS : Injective S := fun v w h => (place r).symm.injective (Prod.ext (congrArg Prod.fst h :)
    (mul_left_cancel₀ (inv_pos.2 h0).ne' (congrArg Prod.snd h :)))
  have himm : IsImmersion (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin r) × ℝ) ∞ e := by
    rcases isEmpty_or_nonempty (slab M a b) with h | ⟨y, hy⟩
    · exact (show IsImmersionOfComplement ℝ (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin r) × ℝ) ∞ e
        from fun y => isEmptyElim y).isImmersion
    · refine Manifold.HalfSpace.isImmersion_of_injective_mfderiv ?_ he fun y u v h =>
        hinj y (hS ((hder y u).symm.trans (h.trans (hder y v))))
      obtain ⟨c, F, hcd, -⟩ := hN y hy.1
      simp only [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin,
        Module.finrank_self] at hcd ⊢
      omega
  have := compactSpace_slab hM a b
  let g : C(slab M a b, X) := ⟨fun y => baseMap f ⟨y.1, y.2.1⟩, (continuous_baseMap hf.1).comp
    (Continuous.subtype_mk continuous_subtype_val _)⟩
  let φ : (EuclideanSpace ℝ (Fin r) × ℝ) × X → (ℕ →₀ ℝ) × X := fun q =>
    (GMTW.ambient r (q.1.1, a + (b - a) * q.1.2), q.2)
  have hgr : (range fun y => φ (e y, g y)) = GMTW.restrict (points (bundleGraph f)) a b := by
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      have h1 : GMTW.time (φ (e y, g y)).1 = y.1.2 0 := (ambient_zero _).trans (htime y)
      exact ⟨(mem_points_bundleGraph hf).2 ⟨⟨y.1, y.2.1⟩, congrArg (GMTW.ambient r) (hpe y).symm,
        rfl⟩, mem_ofPred.2 (h1.symm ▸ y.2.2)⟩
    · rintro ⟨hq, ht⟩
      obtain ⟨y, h1, h2⟩ := (mem_points_bundleGraph hf).1 hq
      have hy : GMTW.time q.1 = y.1.2 0 := by
        rw [← h1]
        exact (ambient_zero _).trans (place_symm_snd y.1)
      let y' : slab M a b := ⟨y.1, y.2, hy ▸ ht⟩
      exact ⟨y', Prod.ext ((congrArg (GMTW.ambient r) (hpe y')).trans h1) h2⟩
  have hR : (range fun y => (e y, g y)) = {q : (EuclideanSpace ℝ (Fin r) × ℝ) × X |
      q.1.2 ∈ Icc (0 : ℝ) 1 ∧ φ q ∈ points (bundleGraph f)} := by
    have hφ : Injective φ := fun q q' h => by
      have h1 := ambient_injective r (congrArg Prod.fst h)
      exact Prod.ext (Prod.ext (congrArg Prod.fst h1 :) (mul_left_cancel₀ h0.ne' (add_left_cancel
        (congrArg Prod.snd h1 :)))) (congrArg Prod.snd h :)
    rw [← hφ.preimage_image (range _), ← range_comp, show (range (φ ∘ _)) = _ from hgr]
    ext q
    refine and_comm.trans (and_congr_left fun _ => ?_)
    rw [mem_ofPred, show GMTW.time (φ q).1 = a + (b - a) * q.1.2 from ambient_zero _]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> nlinarith
  have hI : ∀ y : slab M a b, (e y).2 ∈ Icc (0 : ℝ) 1 := fun y => (hR.subset ⟨y, rfl⟩).1
  have hB : ∀ y : slab M a b, y ∈ (𝓡∂ d).boundary (slab M a b) ↔ ((e y).2 = 0 ∨ (e y).2 = 1) := by
    refine fun y => (hbd y).trans (or_congr ?_ ?_) <;> rw [← htime y]
    · simp [h0.ne']
    · exact ⟨fun h => mul_left_cancel₀ h0.ne' (by linarith), fun h => by rw [h]; ring⟩
  have hq : ∀ y, GMTW.plane θ (g y) = Submodule.map
      ((GMTW.ambient r).comp (LinearMap.id.prodMap ((b - a) • LinearMap.id)))
      (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin r) × ℝ) e y :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r) × ℝ).range := fun y => by
    have hval : ∀ u, (LinearMap.id.prodMap ((b - a) • LinearMap.id) :
        (EuclideanSpace ℝ (Fin r) × ℝ) →ₗ[ℝ] _)
          (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin r) × ℝ) e y u) = (place r).symm
            (mfderiv (𝓡∂ d) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) (Subtype.val : slab M a b → _) y u) :=
      fun u => (congrArg _ (hder y u)).trans (Prod.ext rfl (mul_inv_cancel_left₀ h0.ne' _))
    refine (plane_eq_map_tangentSpace hM hf hs ⟨y.1, y.2.1⟩).trans (le_antisymm ?_ ?_)
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, rfl⟩ := (hran y).ge hv
      exact ⟨_, ⟨u, rfl⟩, congrArg (GMTW.ambient r) (hval u)⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨_, (hran y).le ⟨u, rfl⟩, congrArg (GMTW.ambient r) (hval u).symm⟩
  exact ⟨r, ⟨ε, hε⟩, slab M a b, inferInstance, cs, hman, this, ⟨⟨(a, b), ⟨⟨e, he⟩, ⟨himm,
    (he.continuous.isClosedEmbedding fun y z h => Subtype.ext
      (hS (add_right_cancel h))).isEmbedding⟩⟩, g⟩, hab, hI, hB, hR ▸ hcol, hq⟩, Prod.ext rfl hgr⟩

/-! ### Strings -/

/-- The lift of the part in a slab is the part in that slab of the lift. -/
theorem liftGraph_restrict (Gr : Set ((ℕ →₀ ℝ) × X)) (a b : ℝ) :
    liftGraph θ (GMTW.restrict Gr a b) = liftGraph θ Gr ∩ {z | graphTime z ∈ Icc a b} := by
  ext z
  have h (p : ℕ →₀ ℝ) (hp : ⇑p = timeFirst (z.1.1.1, z.1.1.2.1)) : p 0 = graphTime z :=
    congrFun hp 0
  constructor
  · rintro ⟨⟨p, hp, hpz⟩, hv⟩
    refine ⟨⟨⟨p, hp.1, hpz⟩, hv⟩, ?_⟩
    rw [mem_ofPred, ← h p hpz]
    exact hp.2
  · rintro ⟨⟨⟨p, hp, hpz⟩, hv⟩, hz⟩
    rw [mem_ofPred, ← h p hpz] at hz
    exact ⟨⟨p, ⟨hp, hz⟩, hpz⟩, hv⟩

variable [NeZero d] {k : ℕ}

/-- The structures of the objects and of the morphisms of a string send each tangent vector to
itself. -/
def IsStrictString
    (x : ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) k) : Prop :=
  (∀ i, IsStrict (x.obj i).cylinder) ∧
    ∀ (i j : Fin (k + 1)) (f : i ⟶ j), ∀ G ∈ CobHom.graph? (x.map f), IsStrict G

/-- **A string whose times increase and whose structures are strict comes from the topological
cobordism category.** -/
theorem exists_string_eq
    {x : ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) k}
    (ht : StrictMono fun i => (x.obj i).time (ExtSimplex.vertex 0)) (hx : IsStrictString x) :
    ∃ y : GMTW.Chain θ k, string y = x := by
  let t : Fin (k + 1) → ℝ := fun i => (x.obj i).time (ExtSimplex.vertex 0)
  let G := longGraph (x.map (homOfLE (Fin.zero_le (Fin.last k))))
  have hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d univ G :=
    isStructuredFamily_longGraph _
  have hs : IsStrict G := by
    rintro z ((⟨hz, -⟩ | hz) | ⟨hz, -⟩)
    · exact hx.1 _ z hz
    · rcases h : CobHom.graph? (x.map (homOfLE (Fin.zero_le (Fin.last k)))) with _ | G'
      · rw [h] at hz
        exact hz.elim
      · rw [h] at hz
        exact hx.2 _ _ _ G' h z hz
    · exact hx.1 _ z hz
  have htime : ∀ i, (x.obj i).time = fun _ => t i := fun i =>
    funext fun s => congrArg (x.obj i).time (Subsingleton.elim _ _)
  have hcut : ∀ i, G = longGraph (x.map (homOfLE (Fin.zero_le i)) ≫
      x.map (homOfLE (Fin.le_last i))) := fun i => by
    rw [← x.map_comp]
    rfl
  have hcyl : ∀ i, IsCylindricalAt G fun _ => t i := fun i => by
    rw [hcut i, ← htime i]
    exact isCylindricalAt_longGraph_comp _ _
  have h0 : ∀ i, t 0 ≤ t i := fun i => ht.monotone (Fin.zero_le i)
  have h1 : ∀ i, t i ≤ t (Fin.last k) := fun i => ht.monotone (Fin.le_last i)
  have hobj : ∀ i, GMTW.restrict (GMTW.restrict (points G) (t 0) (t (Fin.last k))) (t i) (t i) =
      GMTW.restrict (points (x.obj i).cylinder) (t i) (t i) := fun i => by
    rw [GMTW.restrict_restrict _ (h0 i) (h1 i)]
    ext q
    refine and_congr_left fun hq => ?_
    let z : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 0 := zeroAt q
    have h2 : setTime ((x.obj i).time (graphParam z)) z = z := by
      rw [htime, le_antisymm hq.1 hq.2]
      exact setTime_self z
    have h3 := setTime_mem_longGraph_comp (x.map (homOfLE (Fin.zero_le i)))
      (x.map (homOfLE (Fin.le_last i))) z
    rwa [h2, ← hcut i] at h3
  let y : GMTW.Chain θ k := ⟨(t, GMTW.restrict (points G) (t 0) (t (Fin.last k))), ht,
    inter_subset_right, fun i => (hobj i).symm ▸ isObject_of_isStrict (hx.1 i) (t i), fun i j hij =>
      (GMTW.restrict_restrict _ (h0 i) (h1 j)).symm ▸
        isMorphism_of_isStrict (ht hij) hG hs (hcyl i) (hcyl j)⟩
  have hyx : ∀ i, object (y.2.2.2.1 i) = x.obj i := fun i =>
    (object_congr (congrArg (Prod.mk (t i)) (hobj i))).trans (object_isObject_of_isStrict (hx.1 i))
  refine ⟨y, CategoryTheory.Functor.ext hyx fun i j f => CobHom.ext_graph ?_⟩
  refine Eq.trans ?_ (CobHom.graph?_eqToHom (hyx i) (hyx j).symm _).symm
  rw [graph?_string]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, show f = 𝟙 i from rfl, x.map_id]
    rfl
  · have hij := lt_of_le_of_ne (leOfHom f) h
    obtain ⟨W, hW⟩ := CobHom.exists_bordism_of_time_ne (x.map f)
      fun h' => (ht hij).ne (congrFun h' (ExtSimplex.vertex 0))
    have hcut' : G = longGraph (x.map (homOfLE (Fin.zero_le i)) ≫
        (x.map f ≫ x.map (homOfLE (Fin.le_last j)))) := by
      rw [← x.map_comp]
      exact hcut i
    rw [if_neg h, hW]
    refine congrArg some ((congrArg (liftGraph θ)
      (GMTW.restrict_restrict _ (h0 i) (h1 j))).trans ?_)
    rw [liftGraph_restrict, liftGraph_points hG hs]
    ext z
    have hz (h2 : (x.obj i).time (graphParam z) ≤ graphTime z)
        (h3 : graphTime z ≤ (x.obj j).time (graphParam z)) : z ∈ G ↔ z ∈ W.graph := by
      rw [hcut', mem_longGraph_comp_of_ge _ _ h2, mem_longGraph_comp_of_le _ _ h3, hW,
        mem_longGraph_bordism W h2 h3]
    rw [htime, htime] at hz
    refine ⟨fun h => (hz h.2.1 h.2.2).1 h.1, fun h => ?_⟩
    have h2 := W.time_le_graphTime z h
    have h3 := W.graphTime_le_time z h
    rw [htime] at h2 h3
    exact ⟨(hz h2 h3).2 h, h2, h3⟩

/-- The strings of the topological cobordism category are the strings without parameters whose times
increase and whose structures are strict. -/
theorem mem_range_string_iff
    {x : ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) k} :
    x ∈ range (string (θ := θ)) ↔
      StrictMono (fun i => (x.obj i).time (ExtSimplex.vertex 0)) ∧ IsStrictString x := by
  refine ⟨?_, fun h => exists_string_eq h.1 h.2⟩
  rintro ⟨y, rfl⟩
  refine ⟨y.2.1, fun i z hz => hz.2, fun i j f G hG => ?_⟩
  rw [graph?_string] at hG
  split_ifs at hG with h
  · cases hG
  · obtain rfl := Option.some.inj hG
    exact fun z hz => hz.2

end CobordismProgram.StrictLift
