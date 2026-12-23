/-
Charts of the Borel construction over Milnor's base.
-/
import Canon.Topology.BorelConstruction
import Canon.Lemmas.MilnorJoin.Principal
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Charts of the Borel construction

Over the open set of the classes of `BG` with non-zero `i`-th weight the bundle `EG → BG` has the
section whose `i`-th group coordinate is `1`, so `EG ×_G X` is a product there.

## Main definitions

* `BorelChart.domain G i`: the open set, `BorelChart.normalRep i` the section.
* `BorelChart.fibreCoord i`: the coordinate in `X` of a point over the domain.
* `BorelChart.mapSpace f`: the map of Borel constructions of an equivariant map.
* `BorelChart.subset D`: the classes of the pairs with second component in `D`.
-/

open MilnorJoin MulAction Set Topology

namespace BorelChart

variable {G : Type} [Group G] [TopologicalSpace G] {X Y : Type} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- Two pairs have the same class exactly when one is a translate of the other. -/
theorem mk_eq_mk_iff {e e' : Point G} {x x' : X} :
    BorelConstruction.mk e x = BorelConstruction.mk e' x' ↔ ∃ g : G, g • e = e' ∧ g • x = x' := by
  constructor
  · intro h
    have hequiv : Equivalence (BorelConstruction.Rel G X) :=
      ⟨fun p => ⟨1, by simp⟩, fun {p q} ⟨g, h⟩ => ⟨g⁻¹, by simp [h]⟩,
        fun {p q r} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by simp [h, h', mul_smul]⟩⟩
    obtain ⟨g, hg⟩ := hequiv.eqvGen_iff.1 (Quot.eqvGen_exact h)
    exact ⟨g, (congrArg Prod.fst hg).symm, (congrArg Prod.snd hg).symm⟩
  · rintro ⟨g, rfl, rfl⟩
    exact Quot.sound ⟨g, rfl⟩

/-- A pair and its translate have the same class. -/
theorem mk_smul_smul (g : G) (e : Point G) (x : X) :
    BorelConstruction.mk (g • e) (g • x) = BorelConstruction.mk e x :=
  (mk_eq_mk_iff.2 ⟨g, rfl, rfl⟩).symm

/-- Every point is the class of a pair. -/
theorem exists_mk (y : borelSpace G X) : ∃ e x, BorelConstruction.mk e x = y := by
  induction y using Quot.ind with
  | mk p => exact ⟨p.1, p.2, rfl⟩

/-- The classes of the pairs with second component in `D`. -/
def subset (D : Set X) : Set (borelSpace G X) :=
  (fun p : Point G × X => BorelConstruction.mk p.1 p.2) '' (univ ×ˢ D)

/-- Membership of a class, for an invariant subset. -/
theorem mk_mem_subset_iff {D : Set X} (hD : ∀ (g : G) x, g • x ∈ D ↔ x ∈ D) {e : Point G} {x : X} :
    BorelConstruction.mk e x ∈ subset D ↔ x ∈ D := by
  refine ⟨?_, fun h => ⟨(e, x), ⟨trivial, h⟩, rfl⟩⟩
  rintro ⟨⟨e', x'⟩, ⟨-, hx'⟩, h⟩
  obtain ⟨g, -, rfl⟩ := mk_eq_mk_iff.1 h
  exact (hD g x').2 hx'

variable (G) in
/-- The classes of the points of `EG` with non-zero `i`-th weight. -/
def domain (i : ℕ) : Set (MilnorJoin.Base G) := MilnorJoin.proj G '' {e | e.weight i ≠ 0}

/-- A class lies in the domain exactly when its weight is non-zero. -/
theorem proj_mem_domain_iff {i : ℕ} {e : Point G} :
    MilnorJoin.proj G e ∈ domain G i ↔ e.weight i ≠ 0 := by
  refine ⟨?_, fun h => ⟨e, h, rfl⟩⟩
  rintro ⟨e', he', h⟩
  obtain ⟨g, rfl⟩ := proj_eq_proj_iff.1 h
  simpa using he'

/-- The domains cover. -/
theorem iUnion_domain : ⋃ i, domain G i = univ :=
  eq_univ_of_forall fun b => by
    obtain ⟨e, rfl⟩ := surjective_proj b
    obtain ⟨i, hi⟩ := exists_weight_ne_zero e
    exact mem_iUnion.2 ⟨i, e, hi, rfl⟩

/-- The translate of a point with `i`-th group coordinate `1`. -/
theorem inv_coord_smul_eq {i : ℕ} {e : Point G} (he : e.weight i ≠ 0) (g : G) :
    ((g • e).coord i)⁻¹ • (g • e) = (e.coord i)⁻¹ • e := by
  rw [smul_coord_of_ne he, smul_smul, mul_inv_rev, inv_mul_cancel_right]

/-- The representative with `i`-th group coordinate `1` of a class in the domain. -/
noncomputable def normalRep (i : ℕ) (b : ↥(domain G i)) : Point G :=
  (b.2.choose.coord i)⁻¹ • b.2.choose

/-- The representative of the class of a point. -/
theorem normalRep_proj {i : ℕ} {e : Point G} (he : e.weight i ≠ 0) :
    normalRep i ⟨MilnorJoin.proj G e, proj_mem_domain_iff.2 he⟩ = (e.coord i)⁻¹ • e := by
  obtain ⟨hw, hp⟩ := (proj_mem_domain_iff.2 he : MilnorJoin.proj G e ∈ domain G i).choose_spec
  obtain ⟨g, hg⟩ := proj_eq_proj_iff.1 hp
  rw [normalRep, ← hg, inv_coord_smul_eq he]

/-- The representative has `i`-th group coordinate `1`, and it represents its class. -/
theorem normalRep_spec (i : ℕ) (b : ↥(domain G i)) :
    (normalRep i b).weight i ≠ 0 ∧ (normalRep i b).coord i = 1 ∧
      MilnorJoin.proj G (normalRep i b) = b.1 := by
  obtain ⟨e, he, h⟩ := b.2
  obtain rfl : ⟨MilnorJoin.proj G e, proj_mem_domain_iff.2 he⟩ = b := Subtype.ext h
  rw [normalRep_proj he]
  exact ⟨by simpa using he, by rw [smul_coord_of_ne he, inv_mul_cancel],
    proj_eq_proj_iff.2 ⟨(e.coord i)⁻¹, rfl⟩⟩

/-- The coordinate in `X` of a point over the domain. -/
noncomputable def fibreCoord (i : ℕ)
    (y : ↥((BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i)) : X :=
  ((exists_mk y.1).choose.coord i)⁻¹ • (exists_mk y.1).choose_spec.choose

/-- The coordinate of a class. -/
theorem fibreCoord_mk {i : ℕ} {e : Point G} (he : e.weight i ≠ 0) (x : X) :
    fibreCoord i ⟨BorelConstruction.mk e x, proj_mem_domain_iff.2 he⟩ = (e.coord i)⁻¹ • x := by
  obtain ⟨g, hg, hgx⟩ := mk_eq_mk_iff.1
    (exists_mk (BorelConstruction.mk e x)).choose_spec.choose_spec.symm
  change ((exists_mk (BorelConstruction.mk e x)).choose.coord i)⁻¹ •
    (exists_mk (BorelConstruction.mk e x)).choose_spec.choose = _
  have key : ∀ e' x', g • e = e' → g • x = x' → (e'.coord i)⁻¹ • x' = (e.coord i)⁻¹ • x := by
    rintro _ _ rfl rfl
    rw [smul_coord_of_ne he, smul_smul, mul_inv_rev, inv_mul_cancel_right]
  exact key _ _ hg hgx

/-- A point over the domain is the class of its representative and its coordinate. -/
theorem mk_normalRep_fibreCoord {i : ℕ}
    (y : ↥((BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i)) :
    BorelConstruction.mk (normalRep i ⟨BorelConstruction.proj y.1, y.2⟩) (fibreCoord i y) =
      y.1 := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨e, x, rfl⟩ := exists_mk y
  have he : e.weight i ≠ 0 := proj_mem_domain_iff.1 hy
  rw [fibreCoord_mk he x]
  exact (congrArg (fun t => BorelConstruction.mk t ((e.coord i)⁻¹ • x)) (normalRep_proj he)).trans
    (mk_smul_smul _ e x)

/-- The coordinate of the class of a representative. -/
theorem fibreCoord_mk_normalRep {i : ℕ} (b : ↥(domain G i)) (x : X)
    (h : BorelConstruction.mk (normalRep i b) x ∈
      (BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i) :
    fibreCoord i ⟨BorelConstruction.mk (normalRep i b) x, h⟩ = x := by
  rw [fibreCoord_mk (normalRep_spec i b).1 x, (normalRep_spec i b).2.1, inv_one, one_smul]

variable [IsTopologicalGroup G]

/-- The domains are open. -/
theorem isOpen_domain (i : ℕ) : IsOpen (domain G i) :=
  isOpenMap_proj _ (isOpen_weight_ne_zero i)

/-- The section is continuous. -/
theorem continuous_normalRep (i : ℕ) : Continuous (normalRep (G := G) i) := by
  have h : IsOpenQuotientMap (MilnorJoin.proj G) :=
    ⟨surjective_proj, MilnorJoin.continuous_proj, isOpenMap_proj⟩
  rw [(h.isQuotientMap.restrictPreimage_isOpen (isOpen_domain i)).continuous_iff]
  have hc : Continuous fun e : ↥(MilnorJoin.proj G ⁻¹' domain G i) => (e.1.coord i)⁻¹ • e.1 :=
    ((continuousOn_coord i).comp_continuous continuous_subtype_val
      fun e => proj_mem_domain_iff.1 e.2).inv.smul continuous_subtype_val
  refine hc.congr fun e => ?_
  exact (normalRep_proj (proj_mem_domain_iff.1 e.2)).symm

variable [ContinuousSMul G X]

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The class map is continuous. -/
theorem continuous_mk :
    Continuous fun p : Point G × X => (BorelConstruction.mk p.1 p.2 : borelSpace G X) :=
  continuous_quot_mk

/-- The class map is an open quotient map. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap fun p : Point G × X =>
      (BorelConstruction.mk p.1 p.2 : borelSpace G X) := by
  refine ⟨fun y => ?_, continuous_mk, fun U hU => ?_⟩
  · obtain ⟨e, x, h⟩ := exists_mk y
    exact ⟨(e, x), h⟩
  · change IsOpen ((fun p : Point G × X => (BorelConstruction.mk p.1 p.2 : borelSpace G X))
      ⁻¹' ((fun p : Point G × X => BorelConstruction.mk p.1 p.2) '' U))
    convert isOpen_iUnion (fun g : G => isOpenMap_smul g U hU) using 1
    ext ⟨e, x⟩
    simp only [mem_preimage, mem_image, mem_iUnion, Prod.exists, mk_eq_mk_iff]
    constructor
    · rintro ⟨a, b, h, g, rfl, rfl⟩
      exact ⟨g, a, b, h, rfl⟩
    · rintro ⟨g, a, b, h, he⟩
      exact ⟨a, b, h, g, congrArg Prod.fst he, congrArg Prod.snd he⟩

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The projection is continuous. -/
theorem continuous_proj :
    Continuous (BorelConstruction.proj : borelSpace G X → Base G) :=
  continuous_quot_lift _ (MilnorJoin.continuous_proj.comp continuous_fst)

/-- The coordinate is continuous. -/
theorem continuous_fibreCoord (i : ℕ) : Continuous (fibreCoord (G := G) (X := X) i) := by
  rw [((isOpenQuotientMap_mk (G := G) (X := X)).isQuotientMap.restrictPreimage_isOpen
    ((isOpen_domain i).preimage continuous_proj)).continuous_iff]
  have hc : Continuous fun p : ↥((fun p : Point G × X =>
      (BorelConstruction.mk p.1 p.2 : borelSpace G X)) ⁻¹'
        ((BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i)) =>
      (p.1.1.coord i)⁻¹ • p.1.2 :=
    ((continuousOn_coord i).comp_continuous (continuous_fst.comp continuous_subtype_val)
      fun p => proj_mem_domain_iff.1 p.2).inv.smul (continuous_snd.comp continuous_subtype_val)
  refine hc.congr fun p => ?_
  exact (fibreCoord_mk (proj_mem_domain_iff.1 p.2) p.1.2).symm

/-- The map of Borel constructions of an equivariant map. -/
def mapSpace (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    C(borelSpace G X, borelSpace G Y) where
  toFun := Quot.lift (fun p => BorelConstruction.mk p.1 (f p.2)) fun p q ⟨g, h⟩ => by
    subst h
    rw [hf]
    exact (mk_smul_smul g p.1 (f p.2)).symm
  continuous_toFun := continuous_quot_lift _
    (continuous_mk.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd)))

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The map on classes. -/
theorem mapSpace_mk (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) (e : Point G) (x : X) :
    mapSpace f hf (BorelConstruction.mk e x) = BorelConstruction.mk e (f x) :=
  rfl

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The map lies over the base. -/
theorem proj_mapSpace (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (y : borelSpace G X) :
    BorelConstruction.proj (mapSpace f hf y) = BorelConstruction.proj y := by
  obtain ⟨e, x, rfl⟩ := exists_mk y
  rfl

end BorelChart
