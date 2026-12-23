/-
The product of a two-dimensional orbifold with an interval.
-/
import Canon.Lemmas.ComplementaryLemmas.Orbifold.FreeChart

/-!
# The product of a two-orbifold with a one-manifold

The product of a two-dimensional orbifold with a one-dimensional manifold with boundary is a
three-dimensional orbifold with boundary. Its charts are the products of the charts of the two
factors, and its isotropy groups are those of the first factor.

## Main definitions and results

* `ComplementaryLemmas.OrbifoldProduct.prodChart`: the product of two charts.
* `ComplementaryLemmas.OrbifoldProduct.prod`: the product orbifold.
* `ComplementaryLemmas.OrbifoldProduct.isotropyEquiv`: its isotropy groups, in a chart.
-/

open Set Topology TopologicalSpace ComplementaryLemmas.FreeChart

universe u v

noncomputable section

namespace ComplementaryLemmas.OrbifoldProduct

/-- The Euclidean plane. -/
abbrev Base : Type := EuclideanSpace ℝ (Fin 2)

/-- The half-line. -/
abbrev Ray : Type := {h : ℝ // 0 ≤ h}

/-- The half-space is the product of the plane with the half-line. -/
def split : EuclideanHalfSpace 3 ≃ₜ Base × Ray where
  toFun y := (!₂[y.1 1, y.1 2], ⟨y.1 0, y.2⟩)
  invFun p := ⟨!₂[(p.2 : ℝ), p.1 0, p.1 1], p.2.2⟩
  left_inv y := Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The product of open sets of the plane and of the half-line. -/
def prodSource (U : Opens Base) (J : Opens Ray) : Opens (EuclideanHalfSpace 3) where
  carrier := split ⁻¹' (U ×ˢ J)
  is_open' := (U.isOpen.prod J.isOpen).preimage split.continuous

/-- The product of open sets is the product of the subspaces. -/
def prodHomeo (U : Opens Base) (J : Opens Ray) : prodSource U J ≃ₜ U × J where
  toFun y := (⟨(split y).1, y.2.1⟩, ⟨(split y).2, y.2.2⟩)
  invFun p := ⟨split.symm (p.1, p.2), by
    show split (split.symm (p.1.1, p.2.1)) ∈ (U : Set Base) ×ˢ (J : Set Ray)
    rw [split.apply_symm_apply]
    exact ⟨p.1.2, p.2.2⟩⟩
  left_inv y := Subtype.ext (split.symm_apply_apply _)
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact congrArg Prod.fst (split.apply_symm_apply _)
    · exact congrArg Prod.snd (split.apply_symm_apply _)
  continuous_toFun :=
    ((split.continuous.comp continuous_subtype_val).fst.subtype_mk _).prodMk
      ((split.continuous.comp continuous_subtype_val).snd.subtype_mk _)
  continuous_invFun := (split.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- A homeomorphism of the first factor acts on the product. -/
def lift (U : Opens Base) (J : Opens Ray) : (U ≃ₜ U) →* (prodSource U J ≃ₜ prodSource U J) where
  toFun g := (prodHomeo U J).trans ((g.prodCongr (Homeomorph.refl J)).trans (prodHomeo U J).symm)
  map_one' := Homeomorph.ext fun y => (prodHomeo U J).symm_apply_apply y
  map_mul' g h := Homeomorph.ext fun y => by
    simp only [Homeomorph.mul_apply, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl

/-- The action on the first factor. -/
theorem prodHomeo_lift {U : Opens Base} {J : Opens Ray} (g : U ≃ₜ U) (y : prodSource U J) :
    prodHomeo U J (lift U J g y) = (g (prodHomeo U J y).1, (prodHomeo U J y).2) :=
  (prodHomeo U J).apply_symm_apply _

/-- The action on the product is faithful. -/
theorem lift_injective {U : Opens Base} {J : Opens Ray} (hJ : (J : Set Ray).Nonempty) :
    Function.Injective (lift U J) := by
  obtain ⟨j, hj⟩ := hJ
  intro g h hgh
  refine Homeomorph.ext fun x => ?_
  have h1 := prodHomeo_lift g ((prodHomeo U J).symm (x, ⟨j, hj⟩))
  rw [hgh, prodHomeo_lift] at h1
  simpa using (congrArg Prod.fst h1).symm

variable {Y : Type u} {Z : Type v} [TopologicalSpace Y] [TopologicalSpace Z]

/-- **The product of two charts.** -/
def prodChart (d : OrbifoldChart (continuousGroupoid Base) Y) (J : Opens Ray) (f : J → Z)
    (hf : IsOpenEmbedding f) :
    OrbifoldChart (continuousGroupoid (EuclideanHalfSpace 3)) (Y × Z) where
  source := prodSource d.source J
  group := d.group.map (lift d.source J)
  finite_group := by
    have := d.finite_group
    exact Finite.Set.finite_image (d.group : Set (d.source ≃ₜ d.source)) _
  group_mem g _ := exists_eq_of_isOpenEmbedding
    ((prodSource d.source J).isOpen.isOpenEmbedding_subtypeVal.comp g.isOpenEmbedding)
  interior_fixedPoints := by
    rintro _ ⟨g, hg, rfl⟩ hne
    have h1 : g ≠ 1 := fun h => hne (by rw [h, map_one])
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have h3 : Prod.fst '' (prodHomeo d.source J '' interior {y | lift d.source J g y = y}) ⊆
        interior {x | g x = x} := by
      refine interior_maximal ?_
        (isOpenMap_fst _ ((prodHomeo d.source J).isOpenMap _ isOpen_interior))
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz' : z ∈ {y | lift d.source J g y = y} := interior_subset hz
      have h4 := prodHomeo_lift g z
      rw [show lift d.source J g z = z from hz'] at h4
      exact (congrArg Prod.fst h4).symm
    have h5 := h3 ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [d.interior_fixedPoints g hg h1] at h5
    exact h5
  proj := Prod.map d.proj f ∘ prodHomeo d.source J
  continuous_proj := (d.continuous_proj.prodMap hf.continuous).comp (prodHomeo _ _).continuous
  isOpenMap_proj := (d.isOpenMap_proj.prodMap hf.isOpenMap).comp (prodHomeo _ _).isOpenMap
  proj_eq_proj_iff x y := by
    constructor
    · intro h
      obtain ⟨g, hg, h1⟩ := (d.proj_eq_proj_iff _ _).1 (congrArg Prod.fst h)
      have h2 := hf.injective (congrArg Prod.snd h)
      exact ⟨_, ⟨g, hg, rfl⟩, (prodHomeo d.source J).injective
        ((prodHomeo_lift g x).trans (Prod.ext h1 h2))⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      rw [Function.comp_apply, Function.comp_apply, prodHomeo_lift]
      exact Prod.ext ((d.proj_eq_proj_iff _ _).2 ⟨g, hg, rfl⟩) rfl

/-- The product of two maps. -/
def prodMap {U V : Opens Base} {J K : Opens Ray} (φ : U → V) (ψ : J → K) :
    prodSource U J → prodSource V K :=
  (prodHomeo V K).symm ∘ Prod.map φ ψ ∘ prodHomeo U J

/-- The product of two maps, in the factors. -/
theorem prodHomeo_prodMap {U V : Opens Base} {J K : Opens Ray} (φ : U → V) (ψ : J → K)
    (x : prodSource U J) : prodHomeo V K (prodMap φ ψ x) = Prod.map φ ψ (prodHomeo U J x) :=
  (prodHomeo V K).apply_symm_apply _

/-- The product of two open embeddings. -/
theorem isOpenEmbedding_prodMap {U V : Opens Base} {J K : Opens Ray} {φ : U → V} {ψ : J → K}
    (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) : IsOpenEmbedding (prodMap φ ψ) :=
  (prodHomeo V K).symm.isOpenEmbedding.comp
    ((hφ.prodMap hψ).comp (prodHomeo U J).isOpenEmbedding)

/-- **The product of two embeddings of charts.** -/
def prodHom {d e : OrbifoldChart (continuousGroupoid Base) Y} (φ : d.Hom id e) {J K : Opens Ray}
    (hJ : (J : Set Ray).Nonempty) {f : J → Z} (hf : IsOpenEmbedding f) {g : K → Z}
    (hg : IsOpenEmbedding g) (ψ : J → K) (h : g ∘ ψ = f) :
    (prodChart d J f hf).Hom id (prodChart e K g hg) where
  toFun := prodMap φ.toFun ψ
  mem := exists_eq_of_isOpenEmbedding
    ((prodSource e.source K).isOpen.isOpenEmbedding_subtypeVal.comp
      (isOpenEmbedding_prodMap (isOpenEmbedding_hom φ)
        ((IsOpenEmbedding.of_comp_iff ψ hg).1 (h ▸ hf))))
  hom := ((lift e.source K).subgroupMap e.group).comp (φ.hom.comp
    (d.group.equivMapOfInjective _ (lift_injective hJ)).symm.toMonoidHom)
  map_apply k x := by
    obtain ⟨k, rfl⟩ := (d.group.equivMapOfInjective _ (lift_injective hJ)).surjective k
    have h1 : (((lift e.source K).subgroupMap e.group).comp (φ.hom.comp
        (d.group.equivMapOfInjective _ (lift_injective hJ)).symm.toMonoidHom))
        (d.group.equivMapOfInjective _ (lift_injective hJ) k) =
        (lift e.source K).subgroupMap e.group (φ.hom k) := by simp
    refine Eq.trans ?_ (congrArg (fun a : e.group.map (lift e.source K) =>
      (a : prodSource e.source K ≃ₜ prodSource e.source K) (prodMap φ.toFun ψ x)) h1).symm
    refine (prodHomeo e.source K).injective ?_
    refine ((prodHomeo_prodMap φ.toFun ψ _).trans ?_).trans
      (prodHomeo_lift (φ.hom k : e.source ≃ₜ e.source) _).symm
    refine (congrArg (Prod.map φ.toFun ψ) (prodHomeo_lift (k : d.source ≃ₜ d.source) x)).trans
      (Eq.trans ?_ (congrArg (fun p : e.source × K => ((φ.hom k : e.source ≃ₜ e.source) p.1, p.2))
        (prodHomeo_prodMap φ.toFun ψ x)).symm)
    exact Prod.ext (φ.map_apply k _) rfl
  proj_apply x := by
    refine (congrArg (Prod.map e.proj g) (prodHomeo_prodMap φ.toFun ψ x)).trans ?_
    exact Prod.ext (φ.proj_apply _) (congrFun h _)

/-- Products of compatible charts are compatible. -/
theorem compatible_prodChart {S : Set (OrbifoldChart (continuousGroupoid Base) Y)}
    {S' : Set (OrbifoldChart (continuousGroupoid (EuclideanHalfSpace 3)) (Y × Z))}
    {d e : OrbifoldChart (continuousGroupoid Base) Y} (h : d.Compatible S e) {J K : Opens Ray}
    {f : J → Z} {hf : IsOpenEmbedding f} {g : K → Z} {hg : IsOpenEmbedding g}
    (hS : ∀ c ∈ S, ∀ (I : Opens Ray) (i : I → J) (hi : IsOpenEmbedding (f ∘ i)),
      (I : Set Ray).Nonempty → (∀ a, (i a : Ray) = a) → prodChart c I (f ∘ i) hi ∈ S') :
    (prodChart d J f hf).Compatible S' (prodChart e K g hg) := by
  rintro _ ⟨⟨x, rfl⟩, y, hy⟩
  obtain ⟨c, hc, ⟨w, hw⟩, ⟨φ⟩, ⟨φ'⟩⟩ := h _ ⟨⟨(prodHomeo d.source J x).1, rfl⟩,
    (prodHomeo e.source K y).1, congrArg Prod.fst hy⟩
  let I : Opens Ray := ⟨Subtype.val '' (f ⁻¹' range g),
    J.isOpen.isOpenMap_subtype_val _ (hg.isOpen_range.preimage hf.continuous)⟩
  have hI : ∀ a : I, ∃ b : J, (b : Ray) = a ∧ f b ∈ range g := fun a => by
    obtain ⟨b, hb, h⟩ := a.2
    exact ⟨b, h, hb⟩
  choose i hi hig using hI
  choose ψ hψ using hig
  have hi' : IsOpenEmbedding i := (IsOpenEmbedding.of_comp_iff _
    J.isOpen.isOpenEmbedding_subtypeVal).1
      ((funext hi : Subtype.val ∘ i = Subtype.val) ▸ I.isOpen.isOpenEmbedding_subtypeVal)
  have hx : ((prodHomeo d.source J x).2 : Ray) ∈ I :=
    ⟨_, ⟨(prodHomeo e.source K y).2, congrArg Prod.snd hy⟩, rfl⟩
  refine ⟨_, hS c hc I i (hf.comp hi') ⟨_, hx⟩ hi, ?_, ⟨prodHom φ ⟨_, hx⟩ _ hf i rfl⟩,
    ⟨prodHom φ' ⟨_, hx⟩ _ hg ψ (funext hψ)⟩⟩
  refine ⟨(prodHomeo c.source I).symm (w, ⟨_, hx⟩), ?_⟩
  show Prod.map c.proj (f ∘ i) (prodHomeo c.source I ((prodHomeo c.source I).symm _)) = _
  rw [Homeomorph.apply_symm_apply]
  exact Prod.ext hw (congrArg f (Subtype.ext (hi _)))

/-- **The isotropy groups** of a product of charts are those of the first factor. -/
theorem isotropy_prodChart (d : OrbifoldChart (continuousGroupoid Base) Y) {J : Opens Ray}
    {f : J → Z} (hf : IsOpenEmbedding f) (y : (prodChart d J f hf).source) :
    (prodChart d J f hf).isotropy y =
      (d.isotropy (prodHomeo d.source J y).1).map (lift d.source J) := by
  ext k
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hy⟩
    exact ⟨g, ⟨hg, (congrArg Prod.fst (prodHomeo_lift g y)).symm.trans
      (congrArg (fun x => (prodHomeo d.source J x).1) hy)⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hy⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, (prodHomeo d.source J).injective
      ((prodHomeo_lift g y).trans (Prod.ext hy rfl))⟩

/-- The isotropy groups of a product of charts have the orders of those of the first factor. -/
theorem card_isotropy_prodChart (d : OrbifoldChart (continuousGroupoid Base) Y) {J : Opens Ray}
    {f : J → Z} (hf : IsOpenEmbedding f) (y : (prodChart d J f hf).source) :
    Nat.card ((prodChart d J f hf).isotropy y) =
      Nat.card (d.isotropy (prodHomeo d.source J y).1) := by
  rw [isotropy_prodChart]
  exact Nat.card_congr ((d.isotropy (prodHomeo d.source J y).1).equivMapOfInjective _
    (lift_injective ⟨_, (prodHomeo d.source J y).2.2⟩)).symm.toEquiv

variable [T2Space Z] (B : Orbifold 2 Y) (S : Set Z)
  (hZ : ∀ z : Z, ∃ (J : Opens Ray) (f : J → Z), IsOpenEmbedding f ∧
    (∀ j, f j ∈ S ↔ ((j : Ray) : ℝ) = 0) ∧ z ∈ range f)

/-- **The product** of a two-orbifold with a one-manifold whose boundary is `S`. -/
def prod : OrbifoldWithBoundary 3 (Y × Z) where
  atlas := {c | ∃ d ∈ B.atlas, ∃ (J : Opens Ray) (f : J → Z) (hf : IsOpenEmbedding f),
    (J : Set Ray).Nonempty ∧ (∀ j, f j ∈ S ↔ ((j : Ray) : ℝ) = 0) ∧ c = prodChart d J f hf}
  t2Space := by
    have := B.t2Space
    infer_instance
  covers := by
    rintro ⟨y, z⟩
    obtain ⟨d, hd, x, rfl⟩ := B.covers y
    obtain ⟨J, f, hf, hS, j, rfl⟩ := hZ z
    refine ⟨_, ⟨d, hd, J, f, hf, ⟨_, j.2⟩, hS, rfl⟩, (prodHomeo d.source J).symm (x, j), ?_⟩
    exact congrArg (Prod.map d.proj f) ((prodHomeo d.source J).apply_symm_apply _)
  compatible := by
    rintro _ ⟨d, hd, J, f, hf, hJ, hS, rfl⟩ _ ⟨e, he, K, g, hg, hK, -, rfl⟩
    exact compatible_prodChart (B.compatible d hd e he) fun c hc I i hi hI hia =>
      ⟨c, hc, I, f ∘ i, hi, hI, fun a => (hS _).trans (by rw [hia]), rfl⟩

/-- The product of a chart with a chart is a chart of the product. -/
theorem isChart_prodChart {d : OrbifoldChart (continuousGroupoid Base) Y} (hd : B.IsChart d)
    {J : Opens Ray} {f : J → Z} (hf : IsOpenEmbedding f) :
    (prod B S hZ).IsChart (prodChart d J f hf) := by
  rintro _ ⟨e, he, K, g, hg, -, -, rfl⟩
  exact compatible_prodChart (hd e he) fun _ _ _ _ _ _ _ => mem_univ _

/-- The boundary of the product lies over the boundary of the one-manifold. -/
theorem exists_height_eq_zero_iff (x : Y × Z) : (∃ c ∈ (prod B S hZ).atlas, ∃ y : c.source,
    c.proj y = x ∧ (y : EuclideanHalfSpace 3).1 0 = 0) ↔ x.2 ∈ S := by
  constructor
  · rintro ⟨_, ⟨d, -, J, f, hf, -, hS, rfl⟩, y, rfl, hy⟩
    exact (hS _).2 hy
  · intro h
    obtain ⟨_, ⟨d, hd, J, f, hf, hJ, hS, rfl⟩, y, rfl⟩ := (prod B S hZ).covers x
    exact ⟨_, ⟨d, hd, J, f, hf, hJ, hS, rfl⟩, y, rfl, (hS _).1 h⟩

end ComplementaryLemmas.OrbifoldProduct
