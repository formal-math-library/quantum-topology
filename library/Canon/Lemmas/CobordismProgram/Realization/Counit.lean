import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.AlgebraicTopology.KanRealization.MapsOut
import Canon.Lemmas.CobordismProgram.Realization.ProdInterval
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.Topology.SimplexLift
import Canon.Topology.Category.DeltaGenerated.Quillen.Pi

/-!
# The realisation of a singular complex

The counit `|Sing T| ⟶ T` evaluates singular simplices, and induces bijections on the homotopy
groups at the points of vertices: a loop of `T` is a singular simplex that is constant on the
boundary, and a homotopy of two of them is, read on `|Δ[n] ⊗ Δ[1]| ≅ |Δ[n]| × I`, the realisation
of a simplicial homotopy.

## Main results

* `CobordismProgram.Realization.counit_toTopSimplexMap`: the counit evaluates.
* `CobordismProgram.Realization.bijective_piMap_counit`: it is bijective on homotopy groups.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open DeltaGeneratedQuillen
open scoped unitInterval Topology Topology.Homotopy

namespace CobordismProgram.Realization

variable {T : TopCat.{u}}

/-- The two descriptions of the characteristic map of a simplex agree. -/
theorem simplexMap_eq_toTopSimplexMap {X : SSet.{u}} {n : ℕ} (y : X _⦋n⦌)
    (z : _root_.stdSimplex ℝ (Fin (n + 1))) :
    SSet.simplexMap y z = SSet.toTopSimplexMap y z := by
  rw [SSet.toTopSimplexMap_apply]
  rfl

/-- The counit evaluates singular simplices. -/
theorem counit_toTopSimplexMap {k : SimplexCategory} (s : (TopCat.toSSet.obj T).obj (op k))
    (z : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    sSetTopAdj.counit.app T (SSet.toTopSimplexMap s z) = TopCat.toSSetObjEquiv T (op k) s z := by
  have h := ConcreteCategory.congr_hom
    (congr_app (sSetTopAdj.right_triangle_components T) (op k)) s
  exact congrArg (fun a => TopCat.toSSetObjEquiv T (op k) a z) h

/-- The counit evaluates the characteristic maps. -/
theorem counit_simplexMap {n : ℕ} (s : (TopCat.toSSet.obj T) _⦋n⦌)
    (z : _root_.stdSimplex ℝ (Fin (n + 1))) :
    sSetTopAdj.counit.app T (SSet.simplexMap s z) = TopCat.toSSetObjEquiv T (op ⦋n⦌) s z := by
  rw [simplexMap_eq_toTopSimplexMap]
  exact counit_toTopSimplexMap s z

variable (x : T)

/-- The vertex of a point in the singular complex. -/
abbrev pointVertex : (TopCat.toSSet.obj T) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm x

/-- The point of that vertex in the realisation. -/
abbrev pointOf : SSet.toTop.obj (TopCat.toSSet.obj T) :=
  SSet.realizationPoint (pointVertex x)

/-- The singular simplex degenerate at a point is constant. -/
theorem toSSetObjEquiv_constSimplex {n : ℕ} (z : _root_.stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv T (op ⦋n⦌) (SSet.constSimplex (pointVertex x) n) z = x :=
  rfl

/-- The counit takes the point of the vertex to the point. -/
theorem counit_pointOf : sSetTopAdj.counit.app T (pointOf x) = x := by
  have h := counit_simplexMap (SSet.constSimplex (pointVertex x) 0) default
  rwa [SSet.simplexMap_constSimplex, toSSetObjEquiv_constSimplex] at h

variable {x} {n : ℕ}

/-- A singular simplex that is constant on the boundary is a sphere at the point. -/
theorem isSphere_of_forall_eq {s : (TopCat.toSSet.obj T) _⦋n + 1⦌}
    (hs : ∀ z, (∃ i, z i = 0) → TopCat.toSSetObjEquiv T (op ⦋n + 1⦌) s z = x) :
    SSet.IsSphere (pointVertex x) s := fun i => by
  refine (TopCat.toSSetObjEquiv T _).injective (ContinuousMap.ext fun z => ?_)
  refine Eq.trans ?_ (toSSetObjEquiv_constSimplex x z).symm
  exact hs _ ⟨i, SimplexCube.map_succAbove_self i z⟩

/-- A loop of the realisation is homotopic to the characteristic map of a sphere. -/
theorem exists_sphere_homotopic
    (α : Ω^ (Fin (n + 1)) (SSet.toTop.obj (TopCat.toSSet.obj T)) (pointOf x)) :
    ∃ s : (TopCat.toSSet.obj T) _⦋n + 1⦌, SSet.IsSphere (pointVertex x) s ∧
      α.1.HomotopicRel ((SSet.simplexMap s).comp
        (stdSimplex.cubeHomeomorph (n + 1) : C(_, _))) (Cube.boundary (Fin (n + 1))) := by
  let θ := stdSimplex.cubeHomeomorph (n + 1)
  let f : C(_root_.stdSimplex ℝ (Fin (n + 2)), SSet.toTop.obj (TopCat.toSSet.obj T)) :=
    α.1.comp (θ.symm : C(_, _))
  have hbd : ∀ z : _root_.stdSimplex ℝ (Fin (n + 2)), (∃ i, z i = 0) → f z = pointOf x :=
    fun z hz => α.2 _ ((stdSimplex.exists_cubeHomeomorph_eq_zero_iff (n + 1) _).1 (by
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, (congrArg (fun w => w.1 i) (θ.apply_symm_apply z)).trans hi⟩))
  obtain ⟨s, -, hs⟩ := SSet.exists_simplex_homotopicRel
    (SSet.const (pointVertex x) : (∂Δ[n + 1] : SSet.{u}) ⟶ _) f fun {m} y t => by
      obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range y.1).1 y.2
      refine (hbd _ ⟨i, Realization.map_apply_eq_zero _ t fun a ha => absurd ⟨a, ha⟩ hi⟩).trans ?_
      exact (SSet.simplexMap_constSimplex (pointVertex x) t).symm
  refine ⟨s, fun i => SSet.simplexMap_injective (ContinuousMap.ext fun z => ?_), ?_⟩
  · rw [SSet.simplexMap_constSimplex, ← SSet.simplexMap_succAbove]
    obtain ⟨H⟩ := hs
    have hz : ∃ j, (_root_.stdSimplex.map i.succAbove z) j = 0 :=
      ⟨i, SimplexCube.map_succAbove_self i z⟩
    exact ((H.apply_one _).symm.trans ((H.eq_fst 1 hz).trans (hbd _ hz)))
  · obtain ⟨H⟩ := hs
    exact ⟨{
      toFun := fun q => H (q.1, θ q.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (θ.continuous.comp continuous_snd))
      map_zero_left := fun c => (H.apply_zero _).trans (congrArg α.1 (θ.symm_apply_apply c))
      map_one_left := fun c => H.apply_one _
      prop' := fun t c hc => (H.eq_fst t ((stdSimplex.exists_cubeHomeomorph_eq_zero_iff _ c).2
        hc)).trans (congrArg α.1 (θ.symm_apply_apply c)) }⟩

/-- Spheres whose singular simplices are homotopic relative to the boundary have characteristic
maps homotopic relative to the boundary. -/
theorem homotopicRel_simplexMap {s s' : (TopCat.toSSet.obj T) _⦋n + 1⦌}
    (hs : SSet.IsSphere (pointVertex x) s)
    (h : (TopCat.toSSetObjEquiv T (op ⦋n + 1⦌) s).HomotopicRel
      (TopCat.toSSetObjEquiv T (op ⦋n + 1⦌) s') {z | ∃ i, z i = 0}) :
    (SSet.simplexMap s).HomotopicRel (SSet.simplexMap s') {z | ∃ i, z i = 0} := by
  obtain ⟨K⟩ := h
  let τ := (⦋n + 1⦌ : SimplexCategory).toTopHomeo
  let F : SSet.toTop.obj (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ T := TopCat.ofHom
    ⟨fun q => K ((prodInterval (Δ[n + 1] : SSet.{u}) q).2,
        τ (prodInterval (Δ[n + 1] : SSet.{u}) q).1),
      K.continuous.comp (((prodInterval _).continuous.snd).prodMk
        (τ.continuous.comp (prodInterval _).continuous.fst))⟩
  let L := sSetTopAdj.homEquiv _ T F
  have hev : ∀ {B : SSet.{u}} (φ : B ⟶ Δ[n + 1] ⊗ Δ[1]) (q : SSet.toTop.obj B),
      sSetTopAdj.counit.app T (SSet.toTop.map (φ ≫ L) q) = F (SSet.toTop.map φ q) := fun φ q => by
    refine (congrArg _ (ConcreteCategory.congr_hom (SSet.toTop.map_comp φ L) q)).trans ?_
    exact ConcreteCategory.congr_hom
      ((Adjunction.homEquiv_counit _ _ _ L).symm.trans
        ((sSetTopAdj.homEquiv _ T).symm_apply_apply F)) (SSet.toTop.map φ q)
  have hend : ∀ (a : (TopCat.toSSet.obj T) _⦋n + 1⦌) (φ : Δ[n + 1] ⟶ Δ[n + 1] ⊗ Δ[1]),
      (∀ q, F (SSet.toTop.map φ q) = TopCat.toSSetObjEquiv T (op ⦋n + 1⦌) a (τ q)) →
        φ ≫ L = SSet.yonedaEquiv.symm a := fun a φ ha => by
    refine (sSetTopAdj.homEquiv _ T).symm.injective ?_
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    ext q
    refine (hev φ q).trans ((ha q).trans ?_)
    obtain ⟨z, rfl⟩ := τ.symm.surjective q
    rw [τ.apply_symm_apply]
    exact (counit_simplexMap a z).symm
  have h₀ := hend s SSet.ι₀ fun q => by
    refine Eq.trans ?_ (K.apply_zero _)
    show K ((prodInterval (Δ[n + 1] : SSet.{u}) _).2,
      τ (prodInterval (Δ[n + 1] : SSet.{u}) _).1) = _
    rw [← prodInterval_symm_zero q, Homeomorph.apply_symm_apply]
  have h₁ := hend s' SSet.ι₁ fun q => by
    refine Eq.trans ?_ (K.apply_one _)
    show K ((prodInterval (Δ[n + 1] : SSet.{u}) _).2,
      τ (prodInterval (Δ[n + 1] : SSet.{u}) _).1) = _
    rw [← prodInterval_symm_one q, Homeomorph.apply_symm_apply]
  have hface : ∀ i, (SSet.stdSimplex.δ i ▷ Δ[1]) ≫ L =
      SSet.const (pointVertex x) := fun i => by
    refine (sSetTopAdj.homEquiv _ T).symm.injective ?_
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    ext q
    refine (hev _ q).trans ?_
    obtain ⟨k, p, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq q
    have hrhs : sSetTopAdj.counit.app T (SSet.toTop.map (SSet.const (pointVertex x))
        (SSet.toTopSimplexMap p z)) = x := by
      rw [SSet.toTop_map_toTopSimplexMap, counit_toTopSimplexMap]
      rfl
    refine Eq.trans ?_ hrhs.symm
    show K ((prodInterval (Δ[n + 1] : SSet.{u}) _).2,
      τ (prodInterval (Δ[n + 1] : SSet.{u}) _).1) = x
    rw [prodInterval_naturality]
    have hz : ∀ u, (τ (SSet.toTop.map (SSet.stdSimplex.δ i) u)) i = 0 := fun u => by
      show (τ (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ i)) u)) i = 0
      rw [SimplexCategory.toTopHomeo_naturality_apply]
      exact SimplexCube.map_succAbove_self i _
    refine (K.eq_fst _ ⟨i, hz _⟩).trans ?_
    obtain ⟨w, hw⟩ := SimplexCube.exists_map_succAbove_eq i _ (hz (prodInterval Δ[n] _).1)
    rw [← hw]
    exact (congrArg (fun a => TopCat.toSSetObjEquiv T (op ⦋n⦌) a w) (hs i)).trans
      (toSSetObjEquiv_constSimplex x w)
  refine ⟨{
    toFun := fun p => SSet.toTop.map L ((prodInterval Δ[n + 1]).symm (τ.symm p.2, p.1))
    continuous_toFun := (SSet.toTop.map L).hom.continuous.comp
      ((prodInterval _).symm.continuous.comp
        ((τ.symm.continuous.comp continuous_snd).prodMk continuous_fst))
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_
    prop' := fun r z ⟨i, hi⟩ => ?_ }⟩
  · dsimp only
    rw [prodInterval_symm_zero]
    exact (ConcreteCategory.congr_hom (SSet.toTop.map_comp SSet.ι₀ L) _).symm.trans
      (congrArg (fun φ => SSet.toTop.map φ (τ.symm z)) h₀)
  · dsimp only
    rw [prodInterval_symm_one]
    exact (ConcreteCategory.congr_hom (SSet.toTop.map_comp SSet.ι₁ L) _).symm.trans
      (congrArg (fun φ => SSet.toTop.map φ (τ.symm z)) h₁)
  · show SSet.toTop.map L ((prodInterval Δ[n + 1]).symm (τ.symm z, r)) = SSet.simplexMap s z
    rw [hs.simplexMap_eq ⟨i, hi⟩]
    obtain ⟨w, rfl⟩ := SimplexCube.exists_map_succAbove_eq i z hi
    have hsymm : τ.symm (_root_.stdSimplex.map i.succAbove w) =
        SSet.toTop.map (SSet.stdSimplex.δ i) ((⦋n⦌ : SimplexCategory).toTopHomeo.symm w) :=
      SimplexCategory.toTopHomeo_symm_naturality_apply (SimplexCategory.δ i) w
    rw [hsymm, prodInterval_symm_naturality]
    refine (ConcreteCategory.congr_hom (SSet.toTop.map_comp _ L) _).symm.trans ?_
    rw [hface]
    obtain ⟨k, p, v, hv⟩ := SSet.exists_toTopSimplexMap_eq
      ((prodInterval (Δ[n] : SSet.{u})).symm ((⦋n⦌ : SimplexCategory).toTopHomeo.symm w, r))
    rw [← hv, SSet.toTop_map_toTopSimplexMap]
    induction k using SimplexCategory.rec with
    | _ m =>
      rw [← simplexMap_eq_toTopSimplexMap]
      exact SSet.simplexMap_constSimplex (pointVertex x) v

/-- **The counit is bijective on homotopy groups** at the point of every vertex. -/
theorem bijective_piMap_counit (x : T) (n : ℕ) :
    Function.Bijective
      (piMap (sSetTopAdj.counit.app T).hom (counit_pointOf x) (n + 1)) := by
  let θ := stdSimplex.cubeHomeomorph (n + 1)
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn' with
    | h α =>
    induction b using Quotient.inductionOn' with
    | h β =>
    obtain ⟨s, hs, hα⟩ := exists_sphere_homotopic α
    obtain ⟨s', -, hβ⟩ := exists_sphere_homotopic β
    let c := (sSetTopAdj.counit.app T).hom
    have key : ((c.comp (SSet.simplexMap s)).comp (θ : C(_, _))).HomotopicRel
        ((c.comp (SSet.simplexMap s')).comp (θ : C(_, _))) (Cube.boundary (Fin (n + 1))) :=
      (ContinuousMap.HomotopicRel.comp_continuousMap hα.symm c).trans
        (ContinuousMap.HomotopicRel.trans (show (c.comp α.1).HomotopicRel (c.comp β.1) _ from
          Quotient.exact' hab) (ContinuousMap.HomotopicRel.comp_continuousMap hβ c))
    have key' : (TopCat.toSSetObjEquiv T (op ⦋n + 1⦌) s).HomotopicRel
        (TopCat.toSSetObjEquiv T (op ⦋n + 1⦌) s') {z | ∃ i, z i = 0} := by
      obtain ⟨K⟩ := key
      have hK : ∀ (a : (TopCat.toSSet.obj T) _⦋n + 1⦌) z,
          c (SSet.simplexMap a (θ (θ.symm z))) = TopCat.toSSetObjEquiv T (op ⦋n + 1⦌) a z :=
        fun a z => by rw [θ.apply_symm_apply]; exact counit_simplexMap a z
      exact ⟨{
        toFun := fun q => K (q.1, θ.symm q.2)
        continuous_toFun := K.continuous.comp
          (continuous_fst.prodMk (θ.symm.continuous.comp continuous_snd))
        map_zero_left := fun z => (K.apply_zero _).trans (hK s z)
        map_one_left := fun z => (K.apply_one _).trans (hK s' z)
        prop' := fun r z hz => (K.eq_fst r
          ((stdSimplex.exists_cubeHomeomorph_eq_zero_iff (n + 1) _).1 (by
            rw [θ.apply_symm_apply]; exact hz))).trans (hK s z) }⟩
    refine Quotient.sound (hα.trans (ContinuousMap.HomotopicRel.trans ?_ hβ.symm))
    obtain ⟨G⟩ := homotopicRel_simplexMap hs key'
    exact ⟨{
      toFun := fun q => G (q.1, θ q.2)
      continuous_toFun := G.continuous.comp
        (continuous_fst.prodMk (θ.continuous.comp continuous_snd))
      map_zero_left := fun c => G.apply_zero _
      map_one_left := fun c => G.apply_one _
      prop' := fun r c hc => G.eq_fst r
        ((stdSimplex.exists_cubeHomeomorph_eq_zero_iff _ c).2 hc) }⟩
  · intro b
    induction b using Quotient.inductionOn' with
    | h γ =>
    let s : (TopCat.toSSet.obj T) _⦋n + 1⦌ :=
      (TopCat.toSSetObjEquiv T (op ⦋n + 1⦌)).symm (γ.1.comp (θ.symm : C(_, _)))
    have he : ∀ z, TopCat.toSSetObjEquiv T (op ⦋n + 1⦌) s z = γ (θ.symm z) := fun z =>
      DFunLike.congr_fun ((TopCat.toSSetObjEquiv T _).apply_symm_apply _) z
    have hs : SSet.IsSphere (pointVertex x) s := isSphere_of_forall_eq fun z hz =>
      (he z).trans (γ.2 _ ((stdSimplex.exists_cubeHomeomorph_eq_zero_iff (n + 1) _).1 (by
        rw [θ.apply_symm_apply]; exact hz)))
    refine ⟨Quotient.mk' ⟨(SSet.simplexMap s).comp (θ : C(_, _)), fun c hc =>
      hs.simplexMap_eq ((stdSimplex.exists_cubeHomeomorph_eq_zero_iff _ c).2 hc)⟩,
      congrArg Quotient.mk' (GenLoop.ext _ _ fun c => ?_)⟩
    exact (counit_simplexMap s (θ c)).trans ((he _).trans (congrArg γ (θ.symm_apply_apply c)))

end CobordismProgram.Realization
