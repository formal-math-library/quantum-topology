/-
The quotient of a space induced along a homomorphism of finite abelian groups.
-/
import Canon.Lemmas.Duality.OrientationDescent
import Canon.Lemmas.Manifold.DiscreteSheets
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Induction of spaces along a homomorphism

Let a finite abelian group `Γ` act on `Y` and let `φ : Γ →* G` be a homomorphism.  The induced
space is the quotient `(G × Y) / Γ` by `h • (g, y) = (g (φ h)⁻¹, h • y)`, with `G` acting by
translations.  If `Γ` acts freely it is covered by the copies of `Y`, is a manifold with `Y`, and
has the orientation of `Y`.

## Main definitions and results

* `CassonGordon.Induced`, `CassonGordon.InducedQuotient`, `CassonGordon.inducedClass`.
* `CassonGordon.inducedClass_eq_iff`, `CassonGordon.eq_one_of_smul_inducedQuotient`.
* `CassonGordon.inducedOrientation`, `CassonGordon.pullbackOrientation_inducedOrientation`.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G Γ Y : Type} [CommGroup G] [CommGroup Γ]

/-- The copies of `Y` indexed by `G`, on which `Γ` acts through `φ`. -/
def Induced (_φ : Γ →* G) (Y : Type) : Type := Sheets G Y

namespace Induced

variable {φ : Γ →* G}

/-- The point `y` of the copy `g`. -/
def mk (φ : Γ →* G) (g : G) (y : Y) : Induced φ Y := Sheets.mk g y

/-- The copy of a point. -/
def index (q : Induced φ Y) : G := Sheets.index q

/-- The point of a point of a copy. -/
def proj (q : Induced φ Y) : Y := Sheets.proj q

/-- A point is given by its copy and its projection. -/
theorem mk_index_proj (q : Induced φ Y) : mk φ (index q) (proj q) = q := rfl

/-- Two points are equal if their copies and projections are. -/
theorem mk_inj {g g' : G} {y y' : Y} : mk φ g y = mk φ g' y' ↔ g = g' ∧ y = y' :=
  ⟨fun h => ⟨congrArg index h, congrArg proj h⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩

variable [TopologicalSpace Y]

instance : TopologicalSpace (Induced φ Y) := inferInstanceAs (TopologicalSpace (Sheets G Y))

instance [T2Space Y] : T2Space (Induced φ Y) := inferInstanceAs (T2Space (Sheets G Y))

instance [Finite G] [CompactSpace Y] : CompactSpace (Induced φ Y) :=
  inferInstanceAs (CompactSpace (Sheets G Y))

instance {H : Type} [TopologicalSpace H] [ChartedSpace H Y] : ChartedSpace H (Induced φ Y) :=
  inferInstanceAs (ChartedSpace H (Sheets G Y))

instance {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H Y] [IsManifold I n Y] :
    IsManifold I n (Induced φ Y) :=
  inferInstanceAs (IsManifold I n (Sheets G Y))

instance [LocallyCompactSpace Y] : LocallyCompactSpace (Induced φ Y) :=
  ⟨fun q U hU => by
    obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds
      (((Sheets.isOpenEmbedding_mk (index q)).continuous.tendsto (proj q)) hU)
    exact ⟨Sheets.mk (index q) '' K,
      (Sheets.isOpenEmbedding_mk (index q)).isOpenMap.image_mem_nhds hK,
      image_subset_iff.2 hKU, hKc.image (Sheets.isOpenEmbedding_mk _).continuous⟩⟩

instance [Nonempty Y] : Nonempty (Induced φ Y) := inferInstanceAs (Nonempty (Sheets G Y))

/-- A copy is openly embedded. -/
theorem isOpenEmbedding_mk (g : G) : IsOpenEmbedding (mk φ g : Y → Induced φ Y) :=
  Sheets.isOpenEmbedding_mk g

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj : Induced φ Y → Y) := Sheets.continuous_proj

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj : Induced φ Y → Y) :=
  Sheets.isLocalHomeomorph_proj

variable [MulAction Γ Y]

omit [TopologicalSpace Y] in
/-- The action of `Γ`. -/
instance : MulAction Γ (Induced φ Y) where
  smul h q := Sheets.map (fun g => g * (φ h)⁻¹) (h • · : Y → Y) q
  one_smul q := by
    show mk φ (index q * (φ 1)⁻¹) ((1 : Γ) • proj q) = q
    rw [map_one, inv_one, mul_one, one_smul, mk_index_proj]
  mul_smul h h' q := by
    show mk φ (index q * (φ (h * h'))⁻¹) ((h * h') • proj q) =
      mk φ (index q * (φ h')⁻¹ * (φ h)⁻¹) (h • h' • proj q)
    rw [mul_smul, map_mul, mul_inv_rev, mul_assoc]

omit [TopologicalSpace Y] in
/-- The action of `Γ` on the point `(g, y)`. -/
theorem smul_mk (h : Γ) (g : G) (y : Y) : h • mk φ g y = mk φ (g * (φ h)⁻¹) (h • y) := rfl

omit [MulAction Γ Y] [TopologicalSpace Y] in
/-- The action of `G`. -/
instance : MulAction G (Induced φ Y) where
  smul a q := Sheets.map (fun g => a * g) id q
  one_smul q := by
    show mk φ (1 * index q) (proj q) = q
    rw [one_mul, mk_index_proj]
  mul_smul a a' q := by
    show mk φ (a * a' * index q) (proj q) = mk φ (a * (a' * index q)) (proj q)
    rw [mul_assoc]

omit [TopologicalSpace Y] in
/-- The two actions commute. -/
theorem smul_comm (a : G) (h : Γ) (q : Induced φ Y) : a • h • q = h • a • q := by
  show mk φ (a * (index q * (φ h)⁻¹)) (h • proj q) = mk φ (a * index q * (φ h)⁻¹) (h • proj q)
  rw [mul_assoc]

omit [MulAction Γ Y] in
instance : ContinuousConstSMul G (Induced φ Y) :=
  ⟨fun _ => Sheets.continuous_map _ continuous_id⟩

instance [ContinuousConstSMul Γ Y] : ContinuousConstSMul Γ (Induced φ Y) :=
  ⟨fun h => Sheets.continuous_map _ (continuous_const_smul h)⟩

omit [TopologicalSpace Y] in
instance [IsCancelSMul Γ Y] : IsCancelSMul Γ (Induced φ Y) where
  right_cancel' h h' q e := IsCancelSMul.right_cancel h h' (proj q) (congrArg proj e)

end Induced

/-- The induced space `(G × Y) / Γ`. -/
abbrev InducedQuotient (φ : Γ →* G) (Y : Type) [TopologicalSpace Y] [MulAction Γ Y] : Type :=
  MulAction.orbitRel.Quotient Γ (Induced φ Y)

variable (φ : Γ →* G) [TopologicalSpace Y] [MulAction Γ Y]

/-- The projection onto the induced space. -/
def inducedProj : C(Induced φ Y, InducedQuotient φ Y) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The class of `(g, y)`. -/
def inducedClass (g : G) : C(Y, InducedQuotient φ Y) :=
  (inducedProj φ).comp ⟨Induced.mk φ g, (Induced.isOpenEmbedding_mk g).continuous⟩

variable {φ}

instance [Nonempty Y] : Nonempty (InducedQuotient φ Y) :=
  ⟨inducedClass φ 1 (Classical.arbitrary Y)⟩

/-- The classes which are equal. -/
theorem inducedClass_eq_iff {g g' : G} {y y' : Y} :
    inducedClass φ g y = inducedClass φ g' y' ↔ ∃ h : Γ, g' * (φ h)⁻¹ = g ∧ h • y' = y :=
  Quotient.eq''.trans
    ⟨fun ⟨h, e⟩ => ⟨h, (Induced.mk_inj.1 e).1, (Induced.mk_inj.1 e).2⟩,
      fun ⟨h, e, e'⟩ => ⟨h, Induced.mk_inj.2 ⟨e, e'⟩⟩⟩

/-- Every point is a class. -/
theorem exists_inducedClass_eq (x : InducedQuotient φ Y) : ∃ g y, inducedClass φ g y = x := by
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective x
  exact ⟨Induced.index q, Induced.proj q, rfl⟩

/-- An element of `G` on the induced space. -/
instance : MulAction G (InducedQuotient φ Y) where
  smul a := Quotient.map (a • ·) fun q q' ⟨h, e⟩ => ⟨h, by
    show h • a • q' = a • q
    rw [← Induced.smul_comm, ← e]⟩
  one_smul x := by
    obtain ⟨q, rfl⟩ := Quotient.mk_surjective x
    exact congrArg (Quotient.mk _) (one_smul G q)
  mul_smul a a' x := by
    obtain ⟨q, rfl⟩ := Quotient.mk_surjective x
    exact congrArg (Quotient.mk _) (mul_smul a a' q)

/-- The action of `G` on a class. -/
theorem smul_inducedClass (a g : G) (y : Y) :
    a • inducedClass φ g y = inducedClass φ (a * g) y := rfl

instance : ContinuousConstSMul G (InducedQuotient φ Y) :=
  ⟨fun a => (continuous_quotient_mk'.comp (continuous_const_smul
      (T := Induced φ Y) a)).quotient_lift
    _⟩

/-- **`G` acts freely** if `Γ` does. -/
theorem eq_one_of_smul_inducedQuotient [IsCancelSMul Γ Y] {a : G} {x : InducedQuotient φ Y}
    (hx : a • x = x) : a = 1 := by
  obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq x
  obtain ⟨h, h1, h2⟩ := inducedClass_eq_iff.1 ((smul_inducedClass a g y).symm.trans hx)
  obtain rfl : h = 1 := IsCancelSMul.right_cancel h 1 y (h2.trans (one_smul Γ y).symm)
  rw [map_one, inv_one, mul_one] at h1
  exact mul_eq_right.1 h1.symm

variable [Finite Γ] [ContinuousConstSMul Γ Y] [IsCancelSMul Γ Y] [T2Space Y]
  [LocallyCompactSpace Y]

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_inducedProj : IsLocalHomeomorph (inducedProj φ (Y := Y)) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ)
    (E := Induced φ Y)).isCoveringMap.isLocalHomeomorph

/-- The class map of a copy is a local homeomorphism. -/
theorem isLocalHomeomorph_inducedClass (g : G) : IsLocalHomeomorph (inducedClass φ g (Y := Y)) :=
  isLocalHomeomorph_inducedProj.comp (Induced.isOpenEmbedding_mk g).isLocalHomeomorph

section Smooth

variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y] [IsManifold (𝓡 4) ∞ Y]
  (hsm : ∀ h : Γ, ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : Y → Y))

omit [Finite Γ] [ContinuousConstSMul Γ Y] [IsCancelSMul Γ Y] [T2Space Y]
  [LocallyCompactSpace Y] in
include hsm in
/-- The action on the copies is smooth. -/
theorem contMDiff_smul_induced (h : Γ) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : Induced φ Y → Induced φ Y) :=
  Sheets.contMDiff_map _ (hsm h)

include hsm

/-- **The induced space is a manifold.** -/
theorem isManifold_inducedQuotient : IsManifold (𝓡 4) ∞ (InducedQuotient φ Y) :=
  MulAction.isManifold_orbitRelQuotient (contMDiff_smul_induced hsm)

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inducedProj :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (inducedProj φ (Y := Y)) :=
  MulAction.isLocalDiffeomorph_quotientMk (contMDiff_smul_induced hsm)

/-- The class map of a copy is smooth. -/
theorem contMDiff_inducedClass (g : G) : ContMDiff (𝓡 4) (𝓡 4) ∞ (inducedClass φ g (Y := Y)) :=
  (isLocalDiffeomorph_inducedProj hsm).contMDiff.comp (Sheets.contMDiff_mk (N := Y) g)

/-- A map out of the induced space is smooth if it is on the classes of every copy. -/
theorem contMDiffAt_of_comp_inducedClass {E' H' Z : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Z]
    [ChartedSpace H' Z] [IsManifold J ∞ Z] {f : InducedQuotient φ Y → Z} {g : G} {y : Y}
    (hf : ContMDiffAt (𝓡 4) J ∞ (f ∘ inducedClass φ g) y) :
    ContMDiffAt (𝓡 4) J ∞ f (inducedClass φ g y) := by
  have := isManifold_inducedQuotient (φ := φ) hsm
  refine ((isLocalDiffeomorph_inducedProj hsm) (Induced.mk φ g y)).contMDiffAt_comp_iff.1 ?_
  have hproj : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (Induced.proj (φ := φ) (Y := Y)) (Induced.mk φ g y) :=
    (Sheets.isLocalDiffeomorph_proj (ι := G) (N := Y)).contMDiff _
  refine ((show ContMDiffAt (𝓡 4) J ∞ (f ∘ inducedClass φ g) (Induced.proj (Induced.mk φ g y))
    from hf).comp _ hproj).congr_of_eventuallyEq ?_
  filter_upwards [(Sheets.isOpen_index (N := Y) g).mem_nhds
    (show Sheets.index (Induced.mk φ g y) = g from rfl)] with q hq
  show f (inducedProj φ q) = f (inducedClass φ g (Induced.proj q))
  rw [show inducedClass φ g (Induced.proj q) = inducedProj φ q from
    congrArg (inducedProj φ) (Induced.mk_inj.2 ⟨hq.symm, rfl⟩)]

/-- **The elements of `G` are smooth.** -/
theorem contMDiff_smul_inducedQuotient (a : G) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (a • · : InducedQuotient φ Y → InducedQuotient φ Y) := fun x => by
  have := isManifold_inducedQuotient (φ := φ) hsm
  obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq x
  refine contMDiffAt_of_comp_inducedClass hsm ?_
  exact contMDiff_inducedClass hsm (a * g) y

end Smooth

section Orientation

variable {n : ℕ} (φ) (O : singularChain Y n → Y → Prop)

/-- The orientation of the induced space given by an orientation of `Y`. -/
def inducedOrientation : singularChain (InducedQuotient φ Y) n → InducedQuotient φ Y → Prop :=
  descentOrientation (inducedProj φ)
    (pullbackOrientation ⟨Induced.proj, Induced.continuous_proj⟩ O)

variable {φ O} (hO : IsOrientation O)
  (hkeep : ∀ h : Γ, MapsOrientation ((Homeomorph.smul h : Y ≃ₜ Y) : C(Y, Y)) O O)

include hkeep in
omit [Finite Γ] [IsCancelSMul Γ Y] [T2Space Y] [LocallyCompactSpace Y] in
/-- The copies of the orientation are kept by `Γ`. -/
theorem exists_deck_induced (q q' : Induced φ Y) (e : inducedProj φ q = inducedProj φ q') :
    ∃ f : C(Induced φ Y, Induced φ Y), Injective f ∧ f q = q' ∧
      (∀ x, inducedProj φ (f x) = inducedProj φ x) ∧
      MapsOrientation f (pullbackOrientation ⟨Induced.proj, Induced.continuous_proj⟩ O)
        (pullbackOrientation ⟨Induced.proj, Induced.continuous_proj⟩ O) := by
  obtain ⟨h, rfl⟩ : ∃ h : Γ, h • q' = q := Quotient.eq''.1 e
  refine ⟨(Homeomorph.smul h⁻¹ : Induced φ Y ≃ₜ Induced φ Y), (Homeomorph.smul h⁻¹).injective,
    inv_smul_smul h q', fun x => Quotient.eq''.2 ⟨h⁻¹, rfl⟩, ?_⟩
  refine mapsOrientation_pullbackOrientation_of_forall (Homeomorph.smul h⁻¹).injective
    (Homeomorph.smul h⁻¹).isOpenMap (fun x x' e' => ?_) fun z x hz => ?_
  · exact MulAction.injective (α := Γ) h⁻¹ (e' : h⁻¹ • Induced.proj x = h⁻¹ • Induced.proj x')
  · rw [← singularChainPush_comp,
      show (⟨Induced.proj, Induced.continuous_proj⟩ : C(Induced φ Y, Y)).comp
        ((Homeomorph.smul h⁻¹ : Induced φ Y ≃ₜ Induced φ Y) : C(Induced φ Y, Induced φ Y)) =
          ((Homeomorph.smul h⁻¹ : Y ≃ₜ Y) : C(Y, Y)).comp ⟨Induced.proj, Induced.continuous_proj⟩
        from rfl, singularChainPush_comp]
    exact hkeep h⁻¹ _ _ hz

include hO hkeep

/-- **The induced orientation is an orientation.** -/
theorem isOrientation_inducedOrientation : IsOrientation (inducedOrientation φ O) :=
  isOrientation_descentOrientation isLocalHomeomorph_inducedProj Quotient.mk_surjective
    (hO.pullback Induced.isLocalHomeomorph_proj) (exists_deck_induced hkeep)

/-- **On every copy it is the orientation of `Y`.** -/
theorem pullbackOrientation_inducedOrientation (g : G) :
    pullbackOrientation (inducedClass φ g) (inducedOrientation φ O) = O := by
  let pr : C(Induced φ Y, Y) := ⟨Induced.proj, Induced.continuous_proj⟩
  let i : C(Y, Induced φ Y) := ⟨Induced.mk φ g, (Induced.isOpenEmbedding_mk g).continuous⟩
  have hI : IsOrientation (pullbackOrientation pr O) := hO.pullback Induced.isLocalHomeomorph_proj
  have hi : MapsOrientation i O (pullbackOrientation pr O) := fun z x hz => by
    refine ⟨range i, (Induced.isOpenEmbedding_mk g).isOpen_range, mem_range_self x, ?_,
      singularChainPush n i z,
      singularChainPush_mem_singularChainsIn n i (S := univ) (fun y _ => mem_range_self y)
        ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _), HomologousRel.refl _ _, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
      exact congrArg i (show a = b from e)
    · rw [← singularChainPush_comp, show pr.comp i = ContinuousMap.id Y from rfl]
      rw [show singularChainPush n (ContinuousMap.id Y) z = z from by
        rw [singularChainPush, Finsupp.lmapDomain_apply,
          show singularSimplexMap n (ContinuousMap.id Y) = id from
            funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]]
      exact hz
  refine ((isOrientation_inducedOrientation hO hkeep).pullback
    (isLocalHomeomorph_inducedClass g)).eq_of_forall_imp hO fun z x hz => ?_
  refine hi.reflect (Induced.isOpenEmbedding_mk g) hO hI ?_
  rw [← pullbackOrientation_descentOrientation isLocalHomeomorph_inducedProj
    Quotient.mk_surjective hI (exists_deck_induced hkeep)]
  exact mapsOrientation_pullbackOrientation_of_comp_eq (Induced.isOpenEmbedding_mk g).injective
    (Induced.isOpenEmbedding_mk g).isOpenMap (p := inducedClass φ g) (fun _ => rfl) z x hz

/-- **The elements of `G` keep the induced orientation.** -/
theorem mapsOrientation_smul_inducedOrientation (a : G) :
    MapsOrientation ((Homeomorph.smul a : InducedQuotient φ Y ≃ₜ InducedQuotient φ Y) :
      C(InducedQuotient φ Y, InducedQuotient φ Y)) (inducedOrientation φ O)
      (inducedOrientation φ O) := by
  refine mapsOrientation_descentOrientation isLocalHomeomorph_inducedProj Quotient.mk_surjective
    (hO.pullback Induced.isLocalHomeomorph_proj) (exists_deck_induced hkeep)
    (Homeomorph.smul a).injective
    (f := ((Homeomorph.smul a : Induced φ Y ≃ₜ Induced φ Y) : C(Induced φ Y, Induced φ Y)))
    (Homeomorph.smul a).injective (Homeomorph.smul a).isOpenMap (fun _ => rfl) ?_
  exact mapsOrientation_pullbackOrientation_of_comp_eq (Homeomorph.smul a).injective
    (Homeomorph.smul a).isOpenMap fun _ => rfl

end Orientation

end CassonGordon
