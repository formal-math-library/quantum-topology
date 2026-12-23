/-
Maps to embedded discs which are equivalences over families of discs in small disjoint regions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Cover.GroupoidEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.Cover.Squares
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Basic

/-!
# Discs in small disjoint regions

A family of discs lies in regions when each disc lies in its region. Shrinking about the centres
brings every family into small disjoint regions, compatibly with maps of systems. So a map of a
system to the embedded discs of a surface is an equivalence of fundamental groupoids as soon as it
is one over the families in small disjoint open regions.

## Main definitions

* `FactorizationHomology.Bridge.discsIn`, `FactorizationHomology.Bridge.shrinkConfig`.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_map_of_regions`.
-/

open Set Function Canon CategoryTheory Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {M : Type u} [TopologicalSpace M] {o : SurfaceOrientation M} {r : ℕ}

variable (o) in
/-- The families of discs each lying in its region. -/
def discsIn (U : Fin r → Set M) : Set (DiscEmbeddings o r) :=
  {e | ∀ i z, e.1 (i, z) ∈ U i}

/-- The discs of a family shrunk about their centres by one factor. -/
def shrinkConfig (r : ℕ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : Canon.DiscConfiguration r r where
  target := id
  centre := 0
  scale _ := t
  scale_ne_zero _ := Complex.ofReal_ne_zero.2 ht.1.ne'
  inside _ := by simp [abs_of_pos ht.1, ht.2]
  separated _ _ hij h := absurd h hij

theorem shrinkConfig_toFun_snd {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (i : Fin r) (z : PlaneDisc) :
    (((shrinkConfig r t ht).toFun (i, z)).2 : ℂ) = t * z :=
  zero_add _

theorem norm_shrinkConfig_le {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (i : Fin r) (z : PlaneDisc) :
    ‖(((shrinkConfig r t ht).toFun (i, z)).2 : ℂ)‖ ≤ ‖(z : ℂ)‖ := by
  rw [shrinkConfig_toFun_snd, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem norm_shrinkConfig_le_self {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (i : Fin r) (z : PlaneDisc) :
    ‖(((shrinkConfig r t ht).toFun (i, z)).2 : ℂ)‖ ≤ t := by
  rw [shrinkConfig_toFun_snd, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  exact mul_le_of_le_one_right ht.1.le (mem_ball_zero_iff.1 z.2).le

theorem segment_mem_Ioc {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (t : I) :
    (1 - (t : ℝ)) * ρ + t ∈ Ioc (0 : ℝ) 1 := by
  constructor
  · rcases t.2.1.eq_or_lt with h | h
    · simp [← h, hρ.1]
    · nlinarith [t.2.2, hρ.1]
  · nlinarith [t.2.2, hρ.2]

theorem continuous_shrinkConfig {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    Continuous fun t : I => shrinkConfig r _ (segment_mem_Ioc hρ t) :=
  continuous_induced_rng.2 (continuous_const.prodMk (continuous_const.prodMk
    (continuous_pi fun _ => Complex.continuous_ofReal.comp (by fun_prop))))

/-- Sets stable under shrinking, the larger shrunk into the smaller by one factor, have equivalent
fundamental groupoids. -/
theorem isEquivalence_inclusion_of_shrink (Z : DiscSystem.{u}) {B S : Set (Z.Y r)} (h : B ⊆ S)
    {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hS : ∀ y ∈ S, Z.pre (shrinkConfig r ρ hρ) y ∈ B)
    (hS' : ∀ t ht, ∀ y ∈ S, Z.pre (shrinkConfig r t ht) y ∈ S)
    (hB : ∀ t ht, ∀ y ∈ B, Z.pre (shrinkConfig r t ht) y ∈ B) :
    (FundamentalGroupoid.map
      (⟨Set.inclusion h, continuous_inclusion h⟩ : C(B, S))).IsEquivalence := by
  let p : C(S, B) := ⟨fun y => ⟨Z.pre (shrinkConfig r ρ hρ) y, hS _ y.2⟩,
    ((Z.pre _).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h0 : shrinkConfig r _ (segment_mem_Ioc hρ 0) = shrinkConfig r ρ hρ := by
    congr 1
    simp
  have h1 : shrinkConfig r _ (segment_mem_Ioc hρ 1) = Canon.DiscConfiguration.relabel 1 := by
    ext i
    · rfl
    · rfl
    · simp [shrinkConfig, Canon.DiscConfiguration.relabel]
  have hc : ∀ A : Set (Z.Y r), Continuous fun q : I × A =>
      Z.pre (shrinkConfig r _ (segment_mem_Ioc hρ q.1)) q.2 := fun A =>
    Z.continuous_pre.comp (((continuous_shrinkConfig hρ).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  refine isEquivalence_map_of_homotopyInverse (g := p) ⟨{
      toFun := fun q => ⟨_, hB _ (segment_mem_Ioc hρ q.1) q.2 q.2.2⟩
      continuous_toFun := (hc B).subtype_mk _
      map_zero_left := fun b => Subtype.ext (congrArg (fun c => Z.pre c b.1) h0)
      map_one_left := fun b => Subtype.ext ((congrArg (fun c => Z.pre c b.1) h1).trans
        (Z.pre_one _)) }⟩ ⟨{
      toFun := fun q => ⟨_, hS' _ (segment_mem_Ioc hρ q.1) q.2 q.2.2⟩
      continuous_toFun := (hc S).subtype_mk _
      map_zero_left := fun y => Subtype.ext (congrArg (fun c => Z.pre c y.1) h0)
      map_one_left := fun y => Subtype.ext ((congrArg (fun c => Z.pre c y.1) h1).trans
        (Z.pre_one _)) }⟩

variable {Z : DiscSystem.{u}} (φ : DiscSystem.Map Z (DiscSystem.disc o))

/-- A map of systems is an equivalence over a set of families that shrinks into another over which
it is one. -/
theorem overFunctor_of_shrink {B S : Set (DiscEmbeddings o r)} (h : B ⊆ S) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hS : ∀ e ∈ S, (shrinkConfig r ρ hρ).precomp e ∈ B)
    (hS' : ∀ t ht, ∀ e ∈ S, (shrinkConfig r t ht).precomp e ∈ S)
    (hB : ∀ t ht, ∀ e ∈ B, (shrinkConfig r t ht).precomp e ∈ B)
    (hBeq : (overFunctor (φ.toMap r) B).IsEquivalence) :
    (overFunctor (φ.toMap r) S).IsEquivalence := by
  refine (isEquivalence_map_iff_of_square
    (⟨Set.inclusion (preimage_mono h), continuous_inclusion _⟩ :
      C((φ.toMap r) ⁻¹' B, (φ.toMap r) ⁻¹' S))
    (⟨Set.inclusion h, continuous_inclusion h⟩ : C(B, S)) rfl ?_
    (isEquivalence_inclusion_of_shrink (DiscSystem.disc o) h hρ hS hS' hB)).1 hBeq
  refine isEquivalence_inclusion_of_shrink Z (preimage_mono h) hρ (fun y hy => ?_)
    (fun t ht y hy => ?_) (fun t ht y hy => ?_) <;>
    rw [mem_preimage, φ.toMap_pre]
  exacts [hS _ hy, hS' t ht _ hy, hB t ht _ hy]

variable (o r) in
/-- A region for each disc, with a radius. -/
structure Aim (p : Set M → Prop) where
  /-- The radius. -/
  radius : ℝ
  /-- The regions. -/
  region : Fin r → Set M
  radius_mem : radius ∈ Ioo (0 : ℝ) 1
  isOpen : ∀ i, IsOpen (region i)
  small : ∀ i, p (region i)
  disjoint : Pairwise (onFun Disjoint region)

/-- The families whose discs, cut down to the radius, lie in the regions. -/
def Aim.hits {p : Set M → Prop} (a : Aim r p) : Set (DiscEmbeddings o r) :=
  {e | ∀ i (z : PlaneDisc), ‖(z : ℂ)‖ ≤ a.radius → e.1 (i, z) ∈ a.region i}

theorem Aim.isOpen_hits {p : Set M → Prop} (a : Aim r p) : IsOpen (a.hits (o := o)) := by
  have hK : IsCompact {z : PlaneDisc | ‖(z : ℂ)‖ ≤ a.radius} := by
    rw [Subtype.isCompact_iff]
    convert isCompact_closedBall (0 : ℂ) a.radius
    ext v
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ mem_closedBall_zero_iff.2 hz, fun hv => ⟨⟨v, mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hv).trans_lt a.radius_mem.2)⟩, mem_closedBall_zero_iff.1 hv, rfl⟩⟩
  have e : a.hits (o := o) = ⋂ i, Subtype.val ⁻¹' {f : C(Fin r × PlaneDisc, M) |
      MapsTo f ({i} ×ˢ {z : PlaneDisc | ‖(z : ℂ)‖ ≤ a.radius}) (a.region i)} := by
    ext x
    simp only [Aim.hits, mem_iInter, mem_preimage, mem_ofPred_eq, MapsTo, Prod.forall]
    exact ⟨fun h i j z hjz => (eq_of_mem_singleton hjz.1) ▸ h j z hjz.2,
      fun h i z hz => h i i z ⟨rfl, hz⟩⟩
  rw [e]
  exact isOpen_iInter_of_finite fun i => (ContinuousMap.isOpen_setOfPred_mapsTo
    (isCompact_singleton.prod hK) (a.isOpen i)).preimage continuous_subtype_val

theorem exists_aim [T2Space M] {p : Set M → Prop} (hp : ∀ U V : Set M, V ⊆ U → p U → p V)
    (hsmall : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ p U) (e : DiscEmbeddings o r) :
    ∃ a : Aim r p, e ∈ a.hits := by
  obtain ⟨N, hN, hd⟩ := (finite_range fun i => e.1 (i, planeDiscCentre)).t2_separation
  choose U hUo hUx hUp using fun i => hsmall (e.1 (i, planeDiscCentre))
  let V : Fin r → Set M := fun i => N (e.1 (i, planeDiscCentre)) ∩ U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hN _).2.inter (hUo i)
  have hev : ∀ i, ∀ᶠ w in 𝓝 planeDiscCentre, e.1 (i, w) ∈ V i := fun i =>
    (e.1.continuous.comp (Continuous.prodMk_right i)).continuousAt.eventually_mem
      ((hV i).mem_nhds ⟨(hN _).1, hUx i⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hev)
  refine ⟨⟨min (δ / 2) (1 / 2), V, ⟨lt_min (half_pos hδ) one_half_pos,
    (min_le_right _ _).trans_lt (by norm_num)⟩, hV, fun i => hp _ _ inter_subset_right (hUp i),
    fun i j hij => ?_⟩, fun i z hz => hball ?_ i⟩
  · exact (hd (mem_range_self i) (mem_range_self j) fun h => hij
      (congrArg Prod.fst (e.2.1.injective h))).mono inter_subset_left inter_subset_left
  · rw [Subtype.dist_eq, show ((planeDiscCentre : PlaneDisc) : ℂ) = 0 from rfl, dist_zero_right]
    exact (hz.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)

/-- A map of a system to embedded discs is an equivalence of fundamental groupoids when it is one
over the families in small disjoint open regions. -/
theorem isEquivalence_map_of_regions [T2Space M] (p : Set M → Prop)
    (hp : ∀ U V : Set M, V ⊆ U → p U → p V) (hsmall : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ p U)
    (h : ∀ U : Fin r → Set M, (∀ i, IsOpen (U i)) → Pairwise (onFun Disjoint U) →
      (∀ i, p (U i)) → (overFunctor (φ.toMap r) (discsIn o U)).IsEquivalence) :
    (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence := by
  refine isEquivalence_map_of_cover (W := fun a : Aim r p => a.hits) (fun a b c d => ?_)
    (fun a => a.isOpen_hits) (fun e => exists_aim hp hsmall e)
  let V : Fin r → Set M := fun i => a.region i ∩ b.region i ∩ (c.region i ∩ d.region i)
  set ρ := min (min a.radius b.radius) (min c.radius d.radius)
  have hρ : ρ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min (lt_min a.radius_mem.1 b.radius_mem.1) (lt_min c.radius_mem.1 d.radius_mem.1),
      ((min_le_left _ _).trans (min_le_left _ _)).trans a.radius_mem.2.le⟩
  have hmono : ∀ (f : Aim r p) t ht, ∀ e ∈ f.hits,
      (shrinkConfig r t ht).precomp e ∈ f.hits (o := o) := fun f t ht e he i z hz =>
    he i _ ((norm_shrinkConfig_le ht i z).trans hz)
  refine overFunctor_of_shrink φ (B := discsIn o V) (fun e he => ?_) hρ (fun e he i z => ?_)
    (fun t ht e he => ⟨⟨hmono a t ht e he.1.1, hmono b t ht e he.1.2⟩,
      hmono c t ht e he.2.1, hmono d t ht e he.2.2⟩)
    (fun t ht e he i z => he i _)
    (h V (fun i => ((a.isOpen i).inter (b.isOpen i)).inter ((c.isOpen i).inter (d.isOpen i)))
      (fun i j hij => (a.disjoint hij).mono (inter_subset_left.trans inter_subset_left)
        (inter_subset_left.trans inter_subset_left))
      fun i => hp _ _ (inter_subset_left.trans inter_subset_left) (a.small i))
  · exact ⟨⟨fun i z _ => (he i z).1.1, fun i z _ => (he i z).1.2⟩,
      fun i z _ => (he i z).2.1, fun i z _ => (he i z).2.2⟩
  · have hz := norm_shrinkConfig_le_self hρ i z
    exact ⟨⟨he.1.1 i _ (hz.trans ((min_le_left _ _).trans (min_le_left _ _))),
      he.1.2 i _ (hz.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩,
      he.2.1 i _ (hz.trans ((min_le_right _ _).trans (min_le_left _ _))),
      he.2.2 i _ (hz.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

end FactorizationHomology.Bridge

end
