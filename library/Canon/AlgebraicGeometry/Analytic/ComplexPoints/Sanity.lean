/-
Tests for the points of a scheme over a topological field.
-/
import Canon.AlgebraicGeometry.Analytic.Analytification.Sanity
import Canon.AlgebraicGeometry.Analytic.ComplexPoints
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.StatementNotions.CompactSupport.ProperPoints
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tests for analytic points

Closed subschemes of affine space have the zeros of their ideal for points, with the subspace
topology; open subschemes are open subspaces; morphisms are continuous, and the points of a proper
scheme over a local field are compact.  The first two facts determine the topology.
The points of an affine scheme are the algebra maps, with Mathlib's topology.

The complex points of the affine line are the complex plane with its usual topology, so they are
connected and not compact, unlike those for the discrete or the Zariski topology.  A point of a
`ℂ`-scheme evaluates a constant function to that constant, `Spec ℂ` has one point and the generic
point of the line has none.  The real points of the circle form the circle.
-/

noncomputable section

namespace ComplexPointsSanity

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme (ValuedPoints)
open AlgebraicGeometry.Scheme.ValuedPoints (eval)
open Analytification.Sanity (affineLine affineLineCoord affineLinePoint eval_affineLinePoint
  eval_affineLineCoord_affineLinePoint top_le_preimage_top continuous_eval)
open FurtherTheory.AnalyticPoints (zerosHomeomorph)

section TopologicalField

variable {K : Type} [Field K] [TopologicalSpace K] {X Y : Over (Spec (CommRingCat.of K))}

/-- The map of points of a morphism of `K`-schemes. -/
def map (f : X ⟶ Y) (p : analyticPoints X) : analyticPoints Y :=
  ⟨p.1 ≫ f.left, (FurtherTheory.AnalyticPoints.map f p).2⟩

/-- The closed subscheme of affine space cut out by an ideal of polynomials. -/
abbrev zeros {σ : Type} (I : Ideal (MvPolynomial σ K)) : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial σ K ⧸ I))))

/-- The coordinates of a point of such a subscheme: the values of the variables. -/
def coordinates {σ : Type} (I : Ideal (MvPolynomial σ K)) (p : analyticPoints (zeros I)) : σ → K :=
  fun i => eval ((Scheme.ΓSpecIso (.of (MvPolynomial σ K ⧸ I))).inv
    (Ideal.Quotient.mk I (MvPolynomial.X i))) p (top_le_preimage_top p)

/-- A morphism of `K`-schemes induces a continuous map of points. -/
theorem continuous_map (f : X ⟶ Y) : Continuous (map f) :=
  FurtherTheory.AnalyticPoints.continuous_map f

/-- The points in a Zariski open form an open set. -/
theorem isOpen_setOf_mem_opens {K : Type} [Field K] [TopologicalSpace K]
    (X : Over (Spec (CommRingCat.of K))) (U : X.left.Opens) :
    IsOpen {p : analyticPoints X | ⊤ ≤ p.1 ⁻¹ᵁ U} :=
  StatementNotions.SchemePoints.isOpen_pointsIn U

/-- The points of an open subscheme form an open subspace. -/
theorem isOpenEmbedding_map (f : X ⟶ Y) [IsOpenImmersion f.left] :
    Topology.IsOpenEmbedding (map f) :=
  FurtherTheory.AnalyticPoints.isOpenEmbedding_map f

/-- The points of a closed subscheme form a closed subspace. -/
theorem isClosedEmbedding_map (f : X ⟶ Y) [IsClosedImmersion f.left] :
    Topology.IsClosedEmbedding (map f) :=
  FurtherTheory.AnalyticPoints.isClosedEmbedding_map f

variable [IsTopologicalDivisionRing K] [T1Space K]

/-- **The points of a closed subscheme of affine space** are the common zeros of its equations, with the
topology of the coordinates; the point of a zero is the evaluation at it. -/
theorem exists_homeomorph_zeros {σ : Type} (I : Ideal (MvPolynomial σ K)) :
    ∃ e : analyticPoints (zeros I) ≃ₜ {a : σ → K | ∀ q ∈ I, MvPolynomial.eval a q = 0},
      (∀ p, (e p).1 = coordinates I p) ∧ ∀ a, (e.symm a).1 =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I (MvPolynomial.eval a.1) a.2)) :=
  ⟨zerosHomeomorph I, fun _ => rfl, fun a => congrArg Subtype.val
    (FurtherTheory.AnalyticPoints.zerosHomeomorph_symm_apply I a)⟩

/-- **Gluing closed subschemes of affine spaces determines the topology**: it is the only choice of
topologies for which these have the subspace topology and open subschemes are open subspaces. -/
theorem eq_of_glued
    (t : ∀ X : Over (Spec (CommRingCat.of K)), TopologicalSpace (analyticPoints X))
    (hclosed : ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)), t (zeros I) =
      TopologicalSpace.induced (coordinates I) Pi.topologicalSpace)
    (hopen : ∀ {X Y : Over (Spec (CommRingCat.of K))} (f : X ⟶ Y) [IsOpenImmersion f.left],
      @Topology.IsOpenEmbedding _ _ (t X) (t Y) (map f))
    (X : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType X.hom] :
    t X = (analyticPoints X).str :=
  FurtherTheory.AnalyticPoints.eq_analyticTopology_of_glued t hclosed hopen X

open FurtherTheory.AnalyticPoints StatementNotions.SchemePoints in
open scoped CommRingCat.HomTopology in
/-- **The points of an affine scheme** `Spec A` are the `K`-algebra maps `A → K`, with Mathlib's
topology on the ring maps, that of pointwise convergence. -/
theorem exists_homeomorph_hom (A : Type) [CommRing A] [Algebra K A] :
    ∃ e : analyticPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A)))) ≃ₜ
        {f : CommRingCat.of A ⟶ CommRingCat.of K // CommRingCat.ofHom (algebraMap K A) ≫ f = 𝟙 _},
      ∀ f, (e.symm f).1 = Spec.map f.1 := by
  let X : Over (Spec (CommRingCat.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A)))
  let ι : A →+* Γ(X.left, ⊤) := (Scheme.ΓSpecIso (.of A)).inv.hom
  let π : MvPolynomial A K →+* Γ(X.left, ⊤) := ι.comp (MvPolynomial.aeval id).toRingHom
  have hX (a : A) : π (MvPolynomial.X a) = ι a := congrArg ι (MvPolynomial.aeval_X id a)
  have hπ : Function.Surjective π := fun g => by
    obtain ⟨a, rfl⟩ := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.surjective g
    exact ⟨MvPolynomial.X a, hX a⟩
  have hC : π.comp MvPolynomial.C = constHom ⊤ := by
    have h := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap K A)))
    have e : X.hom.appLE ⊤ ⊤ (le_preimage_top ⊤) = X.hom.appTop := Scheme.Hom.appLE_eq_app _
    rw [constHom, e]
    refine Eq.trans (RingHom.ext fun c => ?_) h
    exact congrArg ι (MvPolynomial.aeval_C id c)
  let c := (Homeomorph.Set.univ _).symm.trans <| (Homeomorph.setCongr pointsIn_top.symm).trans <|
    chart (@isAffineOpen_top _ (inferInstanceAs (IsAffine (Spec _)))) hπ hC
  have hc : Topology.IsInducing fun p : analyticPoints X => (c p).1 :=
    Topology.IsInducing.subtypeVal.comp c.isInducing
  let e : analyticPoints X ≃
      {f : CommRingCat.of A ⟶ CommRingCat.of K // CommRingCat.ofHom (algebraMap K A) ≫ f = 𝟙 _} :=
    { toFun p := ⟨Spec.preimage (toHom p), Spec.map_injective (by
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]; exact toHom_comp p)⟩
      invFun f := ⟨Spec.map f.1, by
        change Spec.map f.1 ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, f.2]
        rfl⟩
      left_inv p := toHom_injective (Spec.map_preimage _)
      right_inv f := Subtype.ext (Spec.preimage_map _) }
  have he (p : analyticPoints X) : ((e p).1.hom : A → K) = (c p).1 := by
    obtain ⟨f, rfl⟩ := e.symm.surjective p
    rw [e.apply_symm_apply]
    funext a
    have h₁ : (toHom (e.symm f)).appLE ⊤ ⊤ (fun _ _ => trivial) = (Spec.map f.1).appTop :=
      Scheme.Hom.appLE_eq_app _
    have h₂ : (c (e.symm f)).1 a = evalHom (e.symm f) (le_preimage_top_of _) (ι a) :=
      congrArg (evalHom (e.symm f) _) (hX a)
    rw [h₂, evalHom, h₁]
    refine Eq.symm ((congrArg (fun ψ => ψ.hom (ι a)) (Scheme.ΓSpecIso_naturality f.1)).trans ?_)
    exact congrArg f.1.hom (congrArg (fun ψ => ψ.hom a) (Scheme.ΓSpecIso (.of A)).inv_hom_id)
  have hi : Topology.IsInducing e := by
    have hg : Topology.IsInducing fun f : {f : CommRingCat.of A ⟶ CommRingCat.of K //
        CommRingCat.ofHom (algebraMap K A) ≫ f = 𝟙 _} => (f.1.hom : A → K) :=
      (CommRingCat.HomTopology.isEmbedding_hom _ _).isInducing.comp Topology.IsInducing.subtypeVal
    refine (hg.of_comp_iff).1 ?_
    convert hc using 1
    exact funext he
  exact ⟨e.toHomeomorphOfIsInducing hi, fun _ => rfl⟩

omit [IsTopologicalDivisionRing K] [T1Space K] in
/-- The points of a separated scheme over a topological field form a Hausdorff space. -/
theorem t2Space_of_isSeparated [IsTopologicalRing K] [T1Space K] [IsSeparated X.hom] :
    T2Space (analyticPoints X) :=
  StatementNotions.SchemePoints.t2Space_analyticPoints

end TopologicalField

/-- The points of a proper scheme over a local field form a compact space. -/
theorem compactSpace_of_isProper {𝕜 : Type} [NormedField 𝕜] [ProperSpace 𝕜]
    {X : Over (Spec (CommRingCat.of 𝕜))} [IsProper X.hom] : CompactSpace (analyticPoints X) :=
  StatementNotions.SchemePoints.compactSpace_analyticPoints

/-- The structure map of a `ℂ`-scheme carries every point to the identity of `Spec ℂ`, so constant
functions take their values. -/
theorem eval_constant (X : Over (Spec (CommRingCat.of ℂ))) (p : analyticPoints X) (c : ℂ)
    (h : ⊤ ≤ p.1 ⁻¹ᵁ X.hom ⁻¹ᵁ ⊤) :
    eval (X.hom.app ⊤ ((Scheme.ΓSpecIso (.of ℂ)).inv c)) p h = c := by
  have hp : p.1 ≫ X.hom = 𝟙 _ := p.2.trans (by simp)
  have e : X.hom.app ⊤ ≫ p.1.appLE (X.hom ⁻¹ᵁ ⊤) ⊤ h = 𝟙 _ := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [hp]
    simp [Scheme.Hom.appLE]
    exact (Spec (CommRingCat.of ℂ)).presheaf.map_id (Opposite.op ⊤)
  show (Scheme.ΓSpecIso (.of ℂ)).hom ((X.hom.app ⊤ ≫ p.1.appLE (X.hom ⁻¹ᵁ ⊤) ⊤ h).hom
    ((Scheme.ΓSpecIso (.of ℂ)).inv c)) = c
  rw [e]
  simp

/-- The point `Spec ℂ` has one complex point. -/
theorem subsingleton_spec :
    Subsingleton (analyticPoints (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) :=
  Analytification.Sanity.subsingleton_valuedPoints_spec

/-- The point `Spec ℂ` has a complex point. -/
theorem nonempty_spec :
    Nonempty (analyticPoints (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) :=
  Analytification.Sanity.nonempty_valuedPoints_spec

/-- The generic point of the line, `Spec ℂ(t)`, has no complex point: `t - a` is invertible there. -/
theorem isEmpty_ratFunc :
    IsEmpty (analyticPoints (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (RatFunc ℂ)))))) := by
  refine ⟨fun ⟨p, hp⟩ => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = p := ⟨Spec.preimage p, Spec.map_preimage p⟩
  have hC (c : ℂ) : φ.hom (algebraMap ℂ (RatFunc ℂ) c) = c := by
    have hp' : Spec.map (CommRingCat.ofHom (algebraMap ℂ (RatFunc ℂ)) ≫ φ) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := (Spec.map_comp _ _).trans hp
    exact congrArg (fun ψ => ψ.hom c) (Spec.map_injective hp')
  let t : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X
  have hne : t - algebraMap ℂ (RatFunc ℂ) (φ.hom t) ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ), ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr (Polynomial.X_sub_C_ne_zero _)
  refine ((isUnit_iff_ne_zero.mpr hne).map φ.hom).ne_zero ?_
  rw [map_sub, hC, sub_self]

/-- The affine line over `ℂ`. -/
abbrev line : Over (Spec (CommRingCat.of ℂ)) := Over.mk (affineLine (K := ℂ))

/-- The coordinate of a point of the affine line. -/
def coordinate (p : analyticPoints line) : ℂ :=
  eval (R := ℂ) (s := affineLine (K := ℂ)) affineLineCoord p (top_le_preimage_top p)

/-- The point with a given coordinate. -/
def ofCoordinate (a : ℂ) : analyticPoints line := affineLinePoint a

theorem coordinate_ofCoordinate (a : ℂ) : coordinate (ofCoordinate a) = a :=
  eval_affineLineCoord_affineLinePoint a

/-- A point of the line is given by its coordinate. -/
theorem ofCoordinate_coordinate (p : analyticPoints line) : ofCoordinate (coordinate p) = p := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = p := ⟨Spec.preimage p, Spec.map_preimage p⟩
  have hC (c : ℂ) : φ.hom (Polynomial.C c) = c := by
    have hp' : Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)) ≫ φ) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := (Spec.map_comp _ _).trans hp
    exact congrArg (fun ψ => ψ.hom c) (Spec.map_injective hp')
  have hX : coordinate ⟨Spec.map φ, hp⟩ = φ.hom Polynomial.X := by
    have h := congrArg (fun ψ => ψ.hom affineLineCoord) (Scheme.ΓSpecIso_naturality φ)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    change ((Spec.map φ).appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤) le_rfl ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom).hom affineLineCoord = _
    rw [Scheme.Hom.appLE_eq_app]
    refine h.trans ?_
    rw [CommRingCat.hom_inv_apply]
  apply Subtype.ext
  show Spec.map _ = Spec.map φ
  congr 1
  apply CommRingCat.hom_ext
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · exact (Polynomial.aeval_C _ c).trans (hC c).symm
  · exact (Polynomial.aeval_X _).trans hX

/-- Restricting a function does not change its value. -/
theorem eval_restrict {X : Scheme.{0}} {s : X ⟶ Spec (.of ℂ)} {U V : X.Opens} (i : V ≤ U)
    (f : Γ(X, U)) (p : ValuedPoints X s ℂ) (hV : ⊤ ≤ p.1 ⁻¹ᵁ V) (hU : ⊤ ≤ p.1 ⁻¹ᵁ U) :
    eval (X.presheaf.map (homOfLE i).op f) p hV = eval f p hU := by
  show (Scheme.ΓSpecIso (.of ℂ)).hom ((X.presheaf.map (homOfLE i).op ≫ p.1.appLE V ⊤ hV).hom f) = _
  rw [Scheme.Hom.map_appLE]
  rfl

/-- A regular function on an open set of the line is continuous in the coordinate. -/
theorem isOpen_setOf_eval (U : (Spec (CommRingCat.of (Polynomial ℂ))).Opens)
    (f : Γ(Spec (CommRingCat.of (Polynomial ℂ)), U)) (V : Set ℂ) (hV : IsOpen V) :
    IsOpen {a : ℂ | ∃ h : ⊤ ≤ (ofCoordinate a).1 ⁻¹ᵁ U, eval f (ofCoordinate a) h ∈ V} := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨ha, hfa⟩
  let X := Spec (CommRingCat.of (Polynomial ℂ))
  have hx : (ofCoordinate a).1.base default ∈ U := ha (show default ∈ (⊤ : Opens _) from trivial)
  obtain ⟨g, hgU, hxg⟩ := (isAffineOpen_top X).exists_basicOpen_le (V := U)
    ⟨(ofCoordinate a).1.base default, hx⟩ (by exact trivial)
  have hloc := (isAffineOpen_top X).isLocalization_basicOpen g
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj g (X.presheaf.map (homOfLE hgU).op f)
  let G : ℂ → ℂ := fun b => eval g (ofCoordinate b) (fun _ _ => trivial)
  let R' : ℂ → ℂ := fun b => eval r (ofCoordinate b) (fun _ _ => trivial)
  have cont (q : Γ(X, ⊤)) : Continuous fun b => eval q (ofCoordinate b) (fun _ _ => trivial) :=
    (Polynomial.continuous_aeval ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom q)).congr
      fun b => (eval_affineLinePoint q b).symm
  have hmem (b : ℂ) : G b ≠ 0 → ⊤ ≤ (ofCoordinate b).1 ⁻¹ᵁ X.basicOpen g := fun hb => by
    have hu : IsUnit ((ofCoordinate b).1.appLE ⊤ ⊤ (fun _ _ => trivial) g) := by
      have h1 := (isUnit_iff_ne_zero.mpr hb).map (Scheme.ΓSpecIso (.of ℂ)).inv.hom
      simpa [G, eval] using h1
    change IsUnit (((ofCoordinate b).1.appLE ⊤ ((ofCoordinate b).1 ⁻¹ᵁ ⊤) le_rfl).hom g) at hu
    rw [Scheme.Hom.appLE_eq_app] at hu
    exact (Scheme.basicOpen_of_isUnit _ hu).ge.trans (Scheme.preimage_basicOpen _ _).ge
  have hval (b : ℂ) (hb : ⊤ ≤ (ofCoordinate b).1 ⁻¹ᵁ X.basicOpen g) :
      G b ≠ 0 ∧ ∀ h, eval f (ofCoordinate b) h = R' b / G b ^ n := by
    let ev := ((ofCoordinate b).1.appLE (X.basicOpen g) ⊤ hb ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom
    have hres (q : Γ(X, ⊤)) : ev (algebraMap Γ(X, ⊤) Γ(X, X.basicOpen g) q) =
        eval q (ofCoordinate b) (fun _ _ => trivial) :=
      eval_restrict (X.basicOpen_le g) q _ hb _
    have hG : G b ≠ 0 := by
      have h1 := (IsLocalization.Away.algebraMap_isUnit g (S := Γ(X, X.basicOpen g))).map ev
      rw [hres g] at h1
      exact h1.ne_zero
    refine ⟨hG, fun h => ?_⟩
    rw [eq_div_iff (pow_ne_zero n hG), ← eval_restrict hgU f _ hb h]
    have := congrArg ev hr
    rw [map_mul, map_pow, hres g, hres r] at this
    exact this
  have ha' : ⊤ ≤ (ofCoordinate a).1 ⁻¹ᵁ X.basicOpen g := fun z _ => by
    show (ofCoordinate a).1.base z ∈ X.basicOpen g
    rw [Subsingleton.elim z default]
    exact hxg
  obtain ⟨hGa, hfa'⟩ := hval a ha'
  have hc : ContinuousAt (fun b => R' b / G b ^ n) a :=
    (cont r).continuousAt.div ((cont g).continuousAt.pow n) (pow_ne_zero n hGa)
  filter_upwards [(cont g).continuousAt.eventually_ne hGa,
    hc.preimage_mem_nhds (hV.mem_nhds (hfa' ha ▸ hfa))] with b hb hbV
  have hD := hmem b hb
  have hU : ⊤ ≤ (ofCoordinate b).1 ⁻¹ᵁ U := fun z hz => hgU (hD hz)
  exact ⟨hU, ((hval b hD).2 hU).symm ▸ hbV⟩

/-- **The complex points of the affine line are the complex plane**, with its usual topology. -/
def lineHomeomorph : analyticPoints line ≃ₜ ℂ where
  toFun := coordinate
  invFun := ofCoordinate
  left_inv := ofCoordinate_coordinate
  right_inv := coordinate_ofCoordinate
  continuous_toFun := continuous_eval (R := ℂ) (s := affineLine (K := ℂ)) affineLineCoord
  continuous_invFun := continuous_generateFrom_iff.mpr fun _ ⟨U, f, V, hV, hW⟩ =>
    hW ▸ isOpen_setOf_eval U f V hV

/-- The points of the affine line form a connected space, so the topology is not discrete. -/
theorem connectedSpace_line : ConnectedSpace (analyticPoints (Over.mk
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))))) :=
  lineHomeomorph.symm.surjective.connectedSpace lineHomeomorph.symm.continuous

/-- The points of the affine line are not compact, as they are for the Zariski topology. -/
theorem not_compactSpace_line : ¬ CompactSpace (analyticPoints (Over.mk
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))))) := fun _ =>
  (noncompact_univ ℂ) lineHomeomorph.compactSpace.isCompact_univ

/-- The points of a hypersurface in affine space are the zeros of its equation. -/
def hypersurfaceHomeomorph {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [T1Space K] {σ : Type} (f : MvPolynomial σ K) :
    analyticPoints (zeros (Ideal.span {f})) ≃ₜ {a : σ → K | MvPolynomial.eval a f = 0} :=
  (zerosHomeomorph _).trans <| Homeomorph.setCongr <| Set.ext fun a =>
    ⟨fun h => h f (Ideal.mem_span_singleton_self f), fun h q hq => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hq
      rw [map_mul, show MvPolynomial.eval a f = 0 from h, mul_zero]⟩

/-- The conic `x² + y² + 1 = 0` has no real points. -/
theorem isEmpty_realConic : IsEmpty (analyticPoints (zeros (Ideal.span
    {(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1 : MvPolynomial (Fin 2) ℝ)}))) := by
  refine ⟨fun p => ?_⟩
  have h : MvPolynomial.eval (hypersurfaceHomeomorph _ p).1 _ = 0 := (hypersurfaceHomeomorph _ p).2
  rw [map_add, map_add, map_pow, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_X, map_one] at h
  nlinarith

/-- **The real points of the conic `x² + y² = 1` are the circle.** -/
theorem nonempty_realCircle_homeomorph : Nonempty (analyticPoints (zeros (Ideal.span
    {(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)})) ≃ₜ
      Metric.sphere (0 : ℂ) 1) := by
  have he (a : Fin 2 → ℝ) : MvPolynomial.eval a
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) = 0 ↔
        (⟨a 0, a 1⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [map_sub, map_add, map_pow, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_X, map_one,
      mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Complex.sq_norm, Complex.normSq_mk, sub_eq_zero, sq, sq]
  refine ⟨(hypersurfaceHomeomorph _).trans
    { toFun := fun a => ⟨⟨a.1 0, a.1 1⟩, (he _).1 a.2⟩
      invFun := fun z => ⟨![z.1.re, z.1.im], (he _).2 z.2⟩
      left_inv := fun a => Subtype.ext (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun z => rfl
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · have h : Continuous fun a : Fin 2 → ℝ => Complex.equivRealProdCLM.symm (a 0, a 1) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_apply 0).prodMk (continuous_apply 1))
    exact (h.comp continuous_subtype_val).subtype_mk _
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val

/-- The points of the hyperbola `x y = 1` are the non-zero elements of the field. -/
theorem nonempty_hyperbola_homeomorph {K : Type} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T1Space K] : Nonempty (analyticPoints (zeros (Ideal.span
    {(MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) K)})) ≃ₜ Kˣ) := by
  have he (a : Fin 2 → K) : MvPolynomial.eval a
      (MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) K) = 0 ↔ a 0 * a 1 = 1 := by
    rw [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, map_one, sub_eq_zero]
  refine ⟨(hypersurfaceHomeomorph _).trans
    { toFun := fun a => ⟨a.1 0, a.1 1, (he _).1 a.2, (mul_comm _ _).trans ((he _).1 a.2)⟩
      invFun := fun u => ⟨![u, (u⁻¹ : Kˣ)], (he _).2 u.mul_inv⟩
      left_inv := fun a => Subtype.ext (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun u => Units.ext rfl
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · exact Units.continuous_iff.2 ⟨(continuous_apply 0).comp continuous_subtype_val,
      (continuous_apply 1).comp continuous_subtype_val⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact Units.continuous_val
    · exact Units.continuous_val.comp continuous_inv

end ComplexPointsSanity

end
