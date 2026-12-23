import Canon.AlgebraicGeometry.Adic.AdicSpace
import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Mathlib.Topology.Sheaves.PUnit

/-!
# The adic spectrum of the zero ring and of a discrete field

* Over the zero ring the adic spectrum is empty and every Huber pair is sheafy.
* For a discrete field `K` the adic spectrum `Spa(K, K)` is one point, the trivial valuation, and
  the pair `(K, K)` is sheafy. The sections of the structure presheaf over an open containing the
  point evaluate continuously in `K`, compatibly with restriction, hence so do the germs at the
  point.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Limits

universe u

/-- A topological ring with one element is a terminal object among topological rings. -/
def TopCommRingCat.isTerminalOfSubsingleton (R : TopCommRingCat.{u}) [Subsingleton R] :
    IsTerminal R :=
  IsTerminal.ofUniqueHom
    (fun _ => ⟨⟨⟨⟨fun _ => 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩,
      rfl, fun _ _ => Subsingleton.elim _ _⟩, continuous_const⟩)
    (fun _ _ => Subtype.ext (RingHom.ext fun _ => Subsingleton.elim _ _))

namespace Spa

section Zero

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The adic spectrum of a Huber pair on the zero ring is empty: the zero ring carries no
valuation. -/
theorem isEmpty_of_subsingleton [Subsingleton A] (P : HuberPair A) : IsEmpty (Spa P) :=
  ⟨fun x => @ValuativeRel.not_vle_one_zero _ _ x.1
    (Eq.mpr (congrArg (fun t : A => @ValuativeRel.vle A _ x.1 t 0) (Subsingleton.elim (1 : A) 0))
      ((@ValuativeRel.vle_total _ _ x.1 0 0).elim id id))⟩

/-- A ring of sections of the structure presheaf in which `1 = 0` at every presentation is the
zero ring. -/
theorem subsingleton_structureSections (P : HuberPair A) (W : Set (Spa P))
    (h : ∀ p : RationalPresentation A, rationalOpen P p.T p.s ⊆ W →
      (1 : p.CompletedRing) = 0) : Subsingleton (structureSections P W) :=
  subsingleton_of_zero_eq_one (Subtype.ext (funext fun p => (h p.1 p.2).symm))

/-- Every Huber pair on the zero ring is sheafy: its adic spectrum is empty and its rings of
sections are zero. -/
theorem isSheafy_of_subsingleton [Subsingleton A] (P : HuberPair A) : P.IsSheafy :=
  have := isEmpty_of_subsingleton P
  have := subsingleton_structureSections P ((⊥ : Opens (Spa P)) : Set (Spa P)) fun p _ =>
    (map_one p.toCompletedRing).symm.trans
      ((congrArg p.toCompletedRing (Subsingleton.elim (1 : A) 0)).trans (map_zero _))
  TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete
    (Subsingleton.elim (α := TopologicalSpace (Spa P)) _ _) _
    (TopCommRingCat.isTerminalOfSubsingleton (TopCommRingCat.of
      (structureSections P ((⊥ : Opens (Spa P)) : Set (Spa P)))))

end Zero

namespace DiscreteField

/-- The trivial valuation pulled back along a ring map `g : R → F` to a field:
`|a| ≤ |b|` when `g b = 0` implies `g a = 0`. -/
abbrev trivialRel {R F : Type*} [CommRing R] [Field F] (g : R →+* F) : ValuativeRel R where
  vle a b := g b = 0 → g a = 0
  vle_total a b := by
    by_cases ha : g a = 0
    exacts [Or.inl fun _ => ha, Or.inr fun h => absurd h ha]
  vle_trans hxy hyz hz := hxy (hyz hz)
  vle_add hx hy hz := by rw [map_add, hx hz, hy hz, add_zero]
  mul_vle_mul_left {x y} h z := fun hyz => by
    rw [map_mul] at hyz ⊢
    rcases mul_eq_zero.1 hyz with h' | h'
    · rw [h h', zero_mul]
    · rw [h', mul_zero]
  vle_mul_cancel {x y z} hz h := fun hy => by
    have hz' : g z ≠ 0 := fun h0 => hz fun _ => h0
    have h2 := h (by rw [map_mul, hy, zero_mul])
    rw [map_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_right hz'
  not_vle_one_zero h := one_ne_zero ((map_one g).symm.trans (h (map_zero g)))
  vle_mul_comm {x y} h := by rwa [mul_comm x y]

variable (K : Type u) [Field K] [TopologicalSpace K] [DiscreteTopology K]

/-- The trivial valuation of a discrete field `K`, a point of `Spa(K, K)`. -/
def point : Spa (HuberPair.ofDiscrete K) :=
  ⟨trivialRel (RingHom.id K), fun _ => isOpen_discrete _,
    fun _ _ h => (one_ne_zero (α := K) h).elim⟩

/-- Every point of `Spa(K, K)` is the trivial valuation: `|a| ≤ |b|` when `b = 0` implies
`a = 0`. -/
theorem vle_iff (x : Spa (HuberPair.ofDiscrete K)) (a b : K) :
    x.1.vle a b ↔ (b = 0 → a = 0) := by
  let _ : ValuativeRel K := x.1
  constructor
  · intro h hb
    subst hb
    by_contra ha
    apply ValuativeRel.not_vle_one_zero (R := K)
    have h1 := ValuativeRel.mul_vle_mul_left h a⁻¹
    rwa [zero_mul, mul_inv_cancel₀ ha] at h1
  · intro h
    by_cases hb : b = 0
    · rw [h hb, hb]
      exact ValuativeRel.vle_refl _
    · have h1 : a ≤ᵥ 1 := x.2.2 a trivial
      have h2 := ValuativeRel.mul_vle_mul_left (x.2.2 b⁻¹ trivial) b
      rw [inv_mul_cancel₀ hb, one_mul] at h2
      exact ValuativeRel.vle_trans h1 h2

/-- `Spa(K, K)` is the one point `point K`. -/
theorem eq_point (x : Spa (HuberPair.ofDiscrete K)) : x = point K :=
  Subtype.ext (ValuativeRel.ext (funext fun a => funext fun b => propext (vle_iff K x a b)))

/-- `Spa(K, K)` has at most one point. -/
theorem subsingleton : Subsingleton (Spa (HuberPair.ofDiscrete K)) :=
  ⟨fun x y => (eq_point K x).trans (eq_point K y).symm⟩

/-- A presentation whose rational subset is empty has denominator `0`, so that `1 = 0` in its
ring. -/
theorem one_eq_zero_of_subset_bot {p : RationalPresentation K}
    (h : rationalOpen (HuberPair.ofDiscrete K) p.T p.s ⊆
      ((⊥ : Opens (Spa (HuberPair.ofDiscrete K))) : Set (Spa (HuberPair.ofDiscrete K)))) :
    (1 : p.CompletedRing) = 0 := by
  have hs : p.s = 0 := by
    by_contra hs
    have hmem : point K ∈ rationalOpen (HuberPair.ofDiscrete K) p.T p.s :=
      ⟨fun _ _ hs0 => absurd hs0 hs, fun h0 => hs (h0 rfl)⟩
    simpa using h hmem
  have hu : IsUnit (algebraMap K (Localization.Away p.s) p.s) :=
    IsLocalization.Away.algebraMap_isUnit _
  have h0 : algebraMap K (Localization.Away p.s) p.s = 0 :=
    (congrArg (algebraMap K (Localization.Away p.s)) hs).trans (map_zero _)
  have h01 : (1 : p.AwayRing) = 0 := (isUnit_zero_iff.1 (h0 ▸ hu)).symm
  exact (map_one (UniformSpace.Completion.coeRingHom (α := p.AwayRing))).symm.trans
    ((congrArg _ h01).trans (map_zero _))

/-- The Huber pair `(K, K)` of a discrete field is sheafy: its adic spectrum is one point and the
ring of sections over the empty set is zero. -/
theorem isSheafy : (HuberPair.ofDiscrete K).IsSheafy :=
  have := subsingleton K
  have := subsingleton_structureSections (HuberPair.ofDiscrete K)
    ((⊥ : Opens (Spa (HuberPair.ofDiscrete K))) : Set (Spa (HuberPair.ofDiscrete K)))
    fun _ h => one_eq_zero_of_subset_bot K h
  TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete (Subsingleton.elim _ _) _
    (TopCommRingCat.isTerminalOfSubsingleton (TopCommRingCat.of
      (structureSections (HuberPair.ofDiscrete K)
        ((⊥ : Opens (Spa (HuberPair.ofDiscrete K))) : Set (Spa (HuberPair.ofDiscrete K))))))

/-- Over a discrete ring every rational localisation `A(T/s)` is discrete: the discrete ring
topology is one of those whose infimum defines its topology. -/
instance discreteTopology_localizedRing {A : Type u} [CommRing A] [TopologicalSpace A]
    [DiscreteTopology A] (p : RationalPresentation A) :
    DiscreteTopology p.AwayRing := by
  refine ⟨?_⟩
  change p.topology.toTopologicalSpace = ⊥
  let _ : TopologicalSpace (Localization.Away p.s) := ⊥
  have : DiscreteTopology (Localization.Away p.s) := ⟨rfl⟩
  let τ : RingTopology (Localization.Away p.s) := ⟨⊥, inferInstance⟩
  have hmem : τ ∈ {τ : RingTopology (Localization.Away p.s) |
      (∀ U ∈ @nhds _ τ.toTopologicalSpace 0, ∃ G : AddSubgroup (Localization.Away p.s),
        @IsOpen _ τ.toTopologicalSpace (G : Set (Localization.Away p.s)) ∧ (G : Set _) ⊆ U) ∧
      @Continuous _ _ _ τ.toTopologicalSpace (algebraMap A (Localization.Away p.s)) ∧
      ∀ t ∈ p.T, @IsPowerBounded _ _ τ.toTopologicalSpace
        (IsLocalization.mk' (Localization.Away p.s) t ⟨p.s, Submonoid.mem_powers p.s⟩)} := by
    refine ⟨fun U hU => ⟨⊥, isOpen_discrete _, fun x hx => ?_⟩, continuous_of_discreteTopology,
      fun t _ U hU => ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv _ _ => ?_⟩⟩
    · rw [SetLike.mem_coe, AddSubgroup.mem_bot] at hx
      rw [hx]
      exact mem_of_mem_nhds hU
    · rw [Set.mem_singleton_iff.1 hv, zero_mul]
      exact mem_of_mem_nhds hU
  exact le_antisymm (show p.topology ≤ τ from sInf_le hmem) bot_le

/-- Over a discrete ring every rational localisation `A(T/s)` has the discrete uniformity. -/
instance discreteUniformity_localizedRing {A : Type u} [CommRing A] [TopologicalSpace A]
    [DiscreteTopology A] (p : RationalPresentation A) :
    DiscreteUniformity p.AwayRing := by
  rw [discreteUniformity_iff_setRelId_mem_uniformity,
    uniformity_eq_comap_nhds_zero p.AwayRing, nhds_discrete]
  exact ⟨{0}, Filter.mem_pure.2 rfl, fun x hx => (sub_eq_zero.1 hx).symm⟩

/-- The presentation `(∅, 1)` of the whole spectrum `Spa(K, K)`. -/
def unitPresentation : RationalPresentation K :=
  ⟨∅, 1, isOpen_discrete _⟩

/-- The map `K(∅/1) = K[1/1] → K`, the identity on `K`: `1` is invertible in `K`. -/
def localizedToField : (unitPresentation K).AwayRing →+* K :=
  Localization.awayLift (RingHom.id K) 1 isUnit_one

/-- The map `K⟨∅/1⟩ → K`: the completion of the discrete ring `K[1/1]` is the ring itself. -/
def toField : (unitPresentation K).CompletedRing →+* K :=
  (localizedToField K).comp
    (UniformSpace.Completion.extensionHom (RingHom.id (unitPresentation K).AwayRing)
      continuous_id)

/-- The map `K⟨∅/1⟩ → K` is continuous. -/
theorem continuous_toField : Continuous (toField K) :=
  (continuous_of_discreteTopology (f := ⇑(localizedToField K))).comp
    (UniformSpace.Completion.continuous_extension
      (f := ⇑(RingHom.id (unitPresentation K).AwayRing)))

/-- The map `K⟨∅/1⟩ → K` sends the image of `a ∈ K` to `a`. -/
theorem toField_toCompletedRing (a : K) :
    toField K ((unitPresentation K).toCompletedRing a) = a := by
  have h : (unitPresentation K).toCompletedRing a =
      ((algebraMap K (unitPresentation K).AwayRing a :
        (unitPresentation K).AwayRing) : (unitPresentation K).CompletedRing) := rfl
  rw [h, toField, RingHom.comp_apply, UniformSpace.Completion.extensionHom_coe]
  exact IsLocalization.Away.lift_eq (S := Localization.Away (1 : K)) 1 isUnit_one a

/-- A set of points containing a point contains the whole spectrum `U(∅/1) = Spa(K, K)`. -/
theorem subset_of_mem {W : Set (Spa (HuberPair.ofDiscrete K))} {x : Spa (HuberPair.ofDiscrete K)}
    (hx : x ∈ W) :
    rationalOpen (HuberPair.ofDiscrete K) (unitPresentation K).T (unitPresentation K).s ⊆ W :=
  fun y _ => ((eq_point K x).trans (eq_point K y).symm) ▸ hx

/-- The evaluation `𝒪(W) → K⟨∅/1⟩ → K` of the sections over a set `W` containing the point. -/
def ev (W : Set (Spa (HuberPair.ofDiscrete K)))
    (h : rationalOpen (HuberPair.ofDiscrete K) (unitPresentation K).T (unitPresentation K).s ⊆
      W) : structureSections (HuberPair.ofDiscrete K) W →+* K :=
  (toField K).comp ((Pi.evalRingHom
    (fun p : {p : RationalPresentation K //
      rationalOpen (HuberPair.ofDiscrete K) p.T p.s ⊆ W} => p.1.CompletedRing)
        ⟨unitPresentation K, h⟩).comp
    (structureSections (HuberPair.ofDiscrete K) W).subtype)

/-- The evaluation `𝒪(W) → K` is continuous. -/
theorem continuous_ev (W : Set (Spa (HuberPair.ofDiscrete K)))
    (h : rationalOpen (HuberPair.ofDiscrete K) (unitPresentation K).T (unitPresentation K).s ⊆
      W) : Continuous (ev K W h) :=
  (continuous_toField K).comp ((continuous_apply _).comp continuous_subtype_val)

/-- The evaluation of the section given by `a ∈ K` is `a`. -/
theorem ev_toStructureSections (W : Set (Spa (HuberPair.ofDiscrete K)))
    (h : rationalOpen (HuberPair.ofDiscrete K) (unitPresentation K).T (unitPresentation K).s ⊆
      W) (a : K) : ev K W h (toStructureSections (HuberPair.ofDiscrete K) W a) = a :=
  toField_toCompletedRing K a

/-- The evaluations `𝒪(U) → K` over the opens `U` containing a point `x`, as a cocone under the
diagram of the stalk at `x`. -/
def cocone (x : Spa (HuberPair.ofDiscrete K)) :
    Cocone ((OpenNhds.inclusion x).op ⋙
      (structurePresheaf (HuberPair.ofDiscrete K) ⋙ forget₂ TopCommRingCat CommRingCat)) where
  pt := CommRingCat.of K
  ι :=
    { app := fun U => CommRingCat.ofHom (ev K (U.unop.1 : Set _) (subset_of_mem K U.unop.2))
      naturality := fun _ _ _ => by ext; rfl }

/-- The evaluation of the stalk of the structure presheaf at a point of `Spa(K, K)`, induced by
the evaluations of the sections over the opens containing the point. -/
def stalkHom (x : Spa (HuberPair.ofDiscrete K)) :
    TopCat.Presheaf.stalk (C := CommRingCat)
      (structurePresheaf (HuberPair.ofDiscrete K) ⋙ forget₂ TopCommRingCat CommRingCat) x ⟶
      CommRingCat.of K :=
  colimit.desc _ (cocone K x)

/-- The evaluation of a germ is the evaluation of the section. -/
theorem stalkHom_germ (x : Spa (HuberPair.ofDiscrete K))
    (U : Opens (Spa (HuberPair.ofDiscrete K))) (hx : x ∈ U)
    (f : (structurePresheaf (HuberPair.ofDiscrete K)).obj (op U)) :
    (stalkHom K x).hom (TopCat.Presheaf.germ
      (structurePresheaf (HuberPair.ofDiscrete K) ⋙ forget₂ TopCommRingCat CommRingCat) U x hx
        f) = ev K (U : Set _) (subset_of_mem K hx) f :=
  congrArg (fun φ => φ.hom f) (colimit.ι_desc (cocone K x) (op ⟨U, hx⟩))

end DiscreteField

end Spa
