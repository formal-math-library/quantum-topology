import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.DiscFrontier
import Canon.Lemmas.Topology.LogPairCover
import Canon.Topology.IsotopyClasses
import Canon.Topology.Knot.Braid.LawrenceKrammer.Fork
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# The Lawrence–Krammer representation of an arbitrary marked disc

The representation is built for every closed topological disc in the plane, every finite set of
marked interior points and every pair of distinct boundary points.  The configurations are the
unordered pairs of distinct unmarked points; the covering is the pull-back of `exp × exp` along
the two functions whose loop degrees are the exponents of `BraidGroup.windingHom`; a
homeomorphism lifts to it because the Alexander trick, transported by a chart, deforms it to the
identity through injective maps.

## Main definitions

* `Braid.MarkedDisc`: a disc with marked points and two boundary points.
* `Braid.MarkedDisc.coverHomologyRep`: the Lawrence–Krammer representation.
-/

open CategoryTheory unitInterval

namespace Braid

/-- A closed topological disc in the plane with a finite set of marked interior points and two
distinct points of its boundary, the frontier of the disc in the plane: the data from which the
configuration space, its base point and the covering space are built.

See more: bigelow-braid-groups-linear p.1
Convention: a disc is a subset of ℂ homeomorphic to the closed unit disc; its orientation is the one induced from ℂ and is not a field; the set of marked points may be empty. -/
structure MarkedDisc where
  /-- The disc. -/
  carrier : Set ℂ
  /-- The disc is homeomorphic to the closed unit disc. -/
  nonempty_chart : Nonempty (carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)
  /-- The marked points. -/
  marks : Finset ℂ
  marks_subset : (marks : Set ℂ) ⊆ interior carrier
  /-- The first boundary point. -/
  d₁ : ℂ
  /-- The second boundary point. -/
  d₂ : ℂ
  d₁_mem : d₁ ∈ frontier carrier
  d₂_mem : d₂ ∈ frontier carrier
  d₁_ne_d₂ : d₁ ≠ d₂

namespace MarkedDisc

variable (D : MarkedDisc)

/-- A chart of the disc. -/
noncomputable def chart : D.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
  Classical.choice D.nonempty_chart

/-- The homeomorphisms of the disc that fix its boundary pointwise and map the set of marked
points onto itself. -/
def homeoGroup : Subgroup (D.carrier ≃ₜ D.carrier) where
  carrier := {h | (∀ z : D.carrier, (z : ℂ) ∈ frontier D.carrier → h z = z) ∧
    ∀ z : D.carrier, (h z : ℂ) ∈ D.marks ↔ (z : ℂ) ∈ D.marks}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun z hz => ?_, fun z => ?_⟩
    · show a (b z) = z
      rw [hb z hz, ha z hz]
    · show ((a (b z) : D.carrier) : ℂ) ∈ D.marks ↔ _
      rw [ha', hb']
  one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun z hz => ?_, fun z => ?_⟩
    · show a.symm z = z
      rw [Homeomorph.symm_apply_eq, ha z hz]
    · show ((a.symm z : D.carrier) : ℂ) ∈ D.marks ↔ _
      rw [← ha' (a.symm z), Homeomorph.apply_symm_apply]

/-- The braid group of the marked disc: the group of the homeomorphisms above modulo the normal
subgroup of those joined to the identity by an isotopy that stays in the group. -/
abbrev BraidGroup : Type :=
  ↥(D.homeoGroup) ⧸ Homeomorph.isotopicToOne D.homeoGroup

/-- The disc without its marked points. -/
abbrev Unmarked : Type :=
  ↥(D.carrier \ (D.marks : Set ℂ))

/-- The space of unordered pairs of distinct unmarked points. -/
abbrev Config : Type :=
  UnorderedConfigTwo D.Unmarked

/-- A boundary point is an unmarked point of the disc. -/
theorem mem_unmarked_of_mem_frontier {z : ℂ} (hz : z ∈ frontier D.carrier) :
    z ∈ D.carrier \ (D.marks : Set ℂ) :=
  ⟨Complex.frontier_subset_of_chart D.chart hz, fun h => hz.2 (D.marks_subset h)⟩

/-- The base configuration `{d₁, d₂}`. -/
noncomputable def configBase : D.Config :=
  .mk ⟨D.d₁, D.mem_unmarked_of_mem_frontier D.d₁_mem⟩
    ⟨D.d₂, D.mem_unmarked_of_mem_frontier D.d₂_mem⟩ fun h => D.d₁_ne_d₂ (congrArg Subtype.val h)

/-- A homeomorphism of the marked disc applied to an unmarked point. -/
noncomputable def mapPoint (h : D.homeoGroup) (z : D.Unmarked) : D.Unmarked :=
  ⟨h.1 ⟨z, z.2.1⟩, (h.1 ⟨z, z.2.1⟩).2, fun hm =>
    z.2.2 (Finset.mem_coe.2 ((h.2.2 ⟨z, z.2.1⟩).1 (Finset.mem_coe.1 hm)))⟩

/-- The action on unmarked points is continuous. -/
theorem continuous_mapPoint (h : D.homeoGroup) : Continuous (D.mapPoint h) := by
  unfold mapPoint
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.comp (h.1.continuous.comp (continuous_subtype_val.subtype_mk _))

/-- The action on unmarked points is injective. -/
theorem mapPoint_injective (h : D.homeoGroup) : Function.Injective (D.mapPoint h) := fun z z' e =>
  have e' : h.1 ⟨z, z.2.1⟩ = h.1 ⟨z', z'.2.1⟩ :=
    Subtype.ext (congrArg (fun w : D.Unmarked => (w : ℂ)) e)
  Subtype.ext (congrArg (fun w : D.carrier => (w : ℂ)) (h.1.injective e'))

/-- A homeomorphism of the marked disc applied to both points of a pair. -/
noncomputable def configMap (h : D.homeoGroup) : C(D.Config, D.Config) :=
  ⟨Quot.map (fun w => ⟨(D.mapPoint h w.1.1, D.mapPoint h w.1.2),
      fun e => w.2 (D.mapPoint_injective h e)⟩)
    (fun a b hab => by simp only [hab, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]),
    continuous_quot_lift _ (continuous_quot_mk.comp
      (((((D.continuous_mapPoint h).comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((D.continuous_mapPoint h).comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk
          _))⟩

/-- The base configuration is fixed. -/
theorem configMap_base (h : D.homeoGroup) : D.configMap h D.configBase = D.configBase :=
  congrArg (Quot.mk _) (Subtype.ext (Prod.ext
    (Subtype.ext (congrArg (fun w : D.carrier => (w : ℂ)) (h.2.1 _ D.d₁_mem)))
    (Subtype.ext (congrArg (fun w : D.carrier => (w : ℂ)) (h.2.1 _ D.d₂_mem)))))

/-- Pairs of unmarked points form a path connected space. -/
instance pathConnectedSpace_config : PathConnectedSpace D.Config := by
  refine ⟨⟨D.configBase⟩, fun a b => ?_⟩
  induction a using Quot.inductionOn with
  | _ w =>
    induction b using Quot.inductionOn with
    | _ w' =>
      let s : Set ℂ := (fun z : D.carrier => (D.chart z : ℂ)) '' {z | (z : ℂ) ∈ D.marks}
      have hs : s.Countable :=
        ((D.marks.finite_toSet.preimage Subtype.val_injective.injOn).image _).countable
      have hmem : ∀ z : D.Unmarked, (D.chart ⟨z, z.2.1⟩ : ℂ) ∉ s := by
        rintro z ⟨p, hp, hpz⟩
        exact z.2.2 (by
          rw [← D.chart.injective (Subtype.ext hpz) |> congrArg Subtype.val]; exact hp)
      let T : Set (Metric.closedBall (0 : ℂ) 1 × Metric.closedBall (0 : ℂ) 1) :=
        {q | (q.1 : ℂ) ∉ s ∧ (q.2 : ℂ) ∉ s ∧ q.1 ≠ q.2}
      have hw : ∀ w : {p : D.Unmarked × D.Unmarked // p.1 ≠ p.2},
          (D.chart ⟨w.1.1, w.1.1.2.1⟩, D.chart ⟨w.1.2, w.1.2.2.1⟩) ∈ T := fun w =>
        ⟨hmem _, hmem _, fun e => w.2 (Subtype.ext
          (congrArg (fun v : D.carrier => (v : ℂ)) (D.chart.injective e)))⟩
      obtain ⟨γ⟩ := (joinedIn_iff_joined (hw w) (hw w')).1
        (Complex.joinedIn_closedBall_pairs hs (hw w) (hw w'))
      have hback : ∀ q : T, ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) ∉ s →
          ((D.chart.symm z : D.carrier) : ℂ) ∈ D.carrier \ (D.marks : Set ℂ) :=
        fun _ z hz => ⟨(D.chart.symm z).2, fun hm => hz ⟨D.chart.symm z, hm, by simp⟩⟩
      let g : T → D.Config := fun q => .mk ⟨_, hback q q.1.1 q.2.1⟩ ⟨_, hback q q.1.2 q.2.2.1⟩
        fun e => q.2.2.2 (D.chart.symm.injective
          (Subtype.ext (congrArg (fun z : D.Unmarked => (z : ℂ)) e)))
      have hg : Continuous g := by
        refine continuous_quot_mk.comp (Continuous.subtype_mk (Continuous.prodMk
          (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)) _)
        · exact continuous_subtype_val.comp
            (D.chart.symm.continuous.comp (continuous_fst.comp continuous_subtype_val))
        · exact continuous_subtype_val.comp
            (D.chart.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))
      have hgw : ∀ w, g ⟨_, hw w⟩ = Quot.mk _ w := fun w =>
        congrArg (Quot.mk _) (Subtype.ext (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))))
      exact ⟨(γ.map hg).cast (hgw w).symm (hgw w').symm⟩

/-- The function `{x, y} ↦ ∏ (x - p) (y - p)`, whose winding number is the exponent of `q`. -/
noncomputable def turnsAboutMarks : C(D.Config, {z : ℂ // z ≠ 0}) :=
  BraidGroup.punctureProduct (D := D.carrier) D.marks

/-- The function `{x, y} ↦ (x - y) ^ 2`, whose winding number is the exponent of `t`. -/
noncomputable def turnsAboutEachOther : C(D.Config, {z : ℂ // z ≠ 0}) :=
  BraidGroup.discriminant (D := D.carrier) D.marks

/-- The covering space `C̃`: a configuration with a logarithm of the product of its differences
with the marked points and a logarithm of the square of the difference of its two points. -/
abbrev Cover : Type :=
  Complex.LogPairCover D.turnsAboutMarks D.turnsAboutEachOther

/-- The covering transformations. -/
noncomputable def deck : Multiplicative (ℤ × ℤ) →* (D.Cover ≃ₜ D.Cover) :=
  Complex.LogPairCover.deck _ _

/-- The base point of the covering, above the base configuration. -/
noncomputable def coverBase : D.Cover :=
  Complex.LogPairCover.point _ _ D.configBase

/-- The covering projection. -/
noncomputable def proj : D.Cover → D.Config :=
  Complex.LogPairCover.proj _ _

/-- A marked point as a point of the disc. -/
noncomputable def markPoint (p : {p // p ∈ D.marks}) : D.carrier :=
  ⟨p, interior_subset (D.marks_subset p.2)⟩

/-- A homeomorphism of the marked disc permutes the marked points. -/
theorem prod_apply_markPoint (h : D.homeoGroup) (f : ℂ → ℂ) :
    ∏ p ∈ D.marks.attach, f (h.1 (D.markPoint p)) = ∏ p ∈ D.marks, f p := by
  rw [← Finset.prod_attach D.marks f]
  refine Finset.prod_bij (fun p _ => ⟨h.1 (D.markPoint p), (h.2.2 _).2 p.2⟩)
    (fun p _ => Finset.mem_attach _ _) ?_ ?_ (fun p _ => rfl)
  · intro p _ p' _ e
    have e' : h.1 (D.markPoint p) = h.1 (D.markPoint p') :=
      Subtype.ext (congrArg (fun w : {q // q ∈ D.marks} => (w : ℂ)) e)
    exact Subtype.ext (congrArg (fun w : D.carrier => (w : ℂ)) (h.1.injective e'))
  · intro p _
    refine ⟨⟨h.1.symm (D.markPoint p), ?_⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
    · rw [← h.2.2, Homeomorph.apply_symm_apply]
      exact p.2
    · show ((h.1 ⟨_, _⟩ : D.carrier) : ℂ) = p
      exact congrArg Subtype.val (h.1.apply_symm_apply (D.markPoint p))

/-- A self-map of the covering is a lift of `h` when it is continuous, lies above the action of
`h`, commutes with the covering transformations and fixes the base point. -/
def IsLift (h : D.homeoGroup) (F : D.Cover → D.Cover) : Prop :=
  Continuous F ∧ (∀ x, D.proj (F x) = D.configMap h (D.proj x)) ∧
    (∀ a x, F (D.deck a x) = D.deck a (F x)) ∧ F D.coverBase = D.coverBase

/-- Every homeomorphism of the marked disc lifts: the Alexander trick, transported by the chart,
deforms it to the identity through injective maps. -/
theorem exists_isLift (h : D.homeoGroup) : ∃ F, D.IsLift h F := by
  let k : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    (D.chart.symm.trans h.1).trans D.chart
  have hk : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k x = x := by
    intro x hx
    show D.chart (h.1 (D.chart.symm x)) = x
    rw [h.2.1 _ (Complex.mem_frontier_of_norm_chart_eq_one D.chart (by simpa using hx)),
      Homeomorph.apply_symm_apply]
  obtain ⟨A, hA0, hA1, hAhomeo, -⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one k hk
  let J : I × D.carrier → ℂ := fun q => (D.chart.symm (A (q.1, D.chart q.2)) : ℂ)
  have hJ : Continuous J := continuous_subtype_val.comp (D.chart.symm.continuous.comp
    (A.continuous.comp (continuous_fst.prodMk (D.chart.continuous.comp continuous_snd))))
  have hinj : ∀ s, Function.Injective fun z => J (s, z) := fun s _ _ e =>
    D.chart.injective ((hAhomeo s).injective (D.chart.symm.injective (Subtype.ext e)))
  have h0 : ∀ z, J (0, z) = z := fun z => by
    show ((D.chart.symm (A (0, D.chart z)) : D.carrier) : ℂ) = z
    rw [hA0, Homeomorph.symm_apply_apply]
  have h1 : ∀ z, J (1, z) = h.1 z := fun z => by
    show ((D.chart.symm (A (1, D.chart z)) : D.carrier) : ℂ) = _
    rw [hA1]
    simp [k]
  let P : I × {p : D.Unmarked × D.Unmarked // p.1 ≠ p.2} → ℂ := fun q =>
    ∏ p ∈ D.marks.attach, ((J (q.1, ⟨q.2.1.1, q.2.1.1.2.1⟩) - J (q.1, D.markPoint p)) *
      (J (q.1, ⟨q.2.1.2, q.2.1.2.2.1⟩) - J (q.1, D.markPoint p)))
  let S : I × {p : D.Unmarked × D.Unmarked // p.1 ≠ p.2} → ℂ := fun q =>
    (J (q.1, ⟨q.2.1.1, q.2.1.1.2.1⟩) - J (q.1, ⟨q.2.1.2, q.2.1.2.2.1⟩)) ^ 2
  have hPswap : ∀ s a b, b.1 = a.1.swap → P (s, a) = P (s, b) := fun s a b hab => by
    simp only [P, hab, Prod.fst_swap, Prod.snd_swap]
    exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
  have hSswap : ∀ s a b, b.1 = a.1.swap → S (s, a) = S (s, b) := fun s a b hab => by
    simp only [S, hab, Prod.fst_swap, Prod.snd_swap]
    ring
  let G : I × D.Config → ℂ := fun q => Quot.lift (fun w => P (q.1, w)) (hPswap q.1) q.2
  let H : I × D.Config → ℂ := fun q => Quot.lift (fun w => S (q.1, w)) (hSswap q.1) q.2
  have hc : ∀ i : D.Unmarked × D.Unmarked → D.Unmarked, Continuous i →
      Continuous fun q : I × {p : D.Unmarked × D.Unmarked // p.1 ≠ p.2} =>
        J (q.1, ⟨i q.2.1, (i q.2.1).2.1⟩) := fun i hi =>
    hJ.comp (continuous_fst.prodMk ((continuous_subtype_val.comp
      (hi.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _))
  have hP : Continuous P := continuous_finsetProd _ fun p _ =>
    (((hc _ continuous_fst).sub (hJ.comp (continuous_fst.prodMk continuous_const)))).mul
      ((hc _ continuous_snd).sub (hJ.comp (continuous_fst.prodMk continuous_const)))
  have hS : Continuous S := ((hc _ continuous_fst).sub (hc _ continuous_snd)).pow 2
  have hG : Continuous G := isQuotientMap_quot_mk.continuous_lift_prod_right hP
  have hH : Continuous H := isQuotientMap_quot_mk.continuous_lift_prod_right hS
  have hG0 : ∀ q, G q ≠ 0 := by
    rintro ⟨s, c⟩
    induction c using Quot.inductionOn with
    | _ w =>
      refine Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero ?_ ?_ <;>
        refine sub_ne_zero.2 fun e => ?_
      · have hz : ((w.1.1 : ℂ)) = (p : ℂ) := congrArg Subtype.val (hinj s e)
        exact w.1.1.2.2 (by rw [hz]; exact p.2)
      · have hz : ((w.1.2 : ℂ)) = (p : ℂ) := congrArg Subtype.val (hinj s e)
        exact w.1.2.2.2 (by rw [hz]; exact p.2)
  have hH0 : ∀ q, H q ≠ 0 := by
    rintro ⟨s, c⟩
    induction c using Quot.inductionOn with
    | _ w => exact pow_ne_zero 2 (sub_ne_zero.2 fun e =>
        w.2 (Subtype.ext (congrArg (fun v : D.carrier => (v : ℂ)) (hinj s e))))
  obtain ⟨F, hF, hFp, hFd, hFb⟩ := Complex.LogPairCover.exists_lift
    D.turnsAboutMarks D.turnsAboutEachOther (D.configMap h) (D.configMap_base h)
    hG hG0
    (fun c => by
      induction c using Quot.inductionOn with
      | _ w =>
        show ∏ p ∈ D.marks.attach, ((J (0, _) - J (0, D.markPoint p)) *
          (J (0, _) - J (0, D.markPoint p))) = ∏ p ∈ D.marks, ((w.1.1 : ℂ) - p) * ((w.1.2 : ℂ) - p)
        simp only [h0]
        exact Finset.prod_attach D.marks fun p => ((w.1.1 : ℂ) - p) * ((w.1.2 : ℂ) - p))
    (fun c => by
      induction c using Quot.inductionOn with
      | _ w =>
        show ∏ p ∈ D.marks.attach, ((J (1, _) - J (1, D.markPoint p)) *
            (J (1, _) - J (1, D.markPoint p))) =
          ∏ p ∈ D.marks, (((D.mapPoint h w.1.1 : D.Unmarked) : ℂ) - p) *
            (((D.mapPoint h w.1.2 : D.Unmarked) : ℂ) - p)
        simp only [h1]
        exact D.prod_apply_markPoint h fun z =>
          (((D.mapPoint h w.1.1 : D.Unmarked) : ℂ) - z) *
            (((D.mapPoint h w.1.2 : D.Unmarked) : ℂ) - z))
    hH hH0
    (fun c => by
      induction c using Quot.inductionOn with
      | _ w =>
        show (J (0, _) - J (0, _)) ^ 2 = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2
        simp only [h0])
    (fun c => by
      induction c using Quot.inductionOn with
      | _ w =>
        show (J (1, _) - J (1, _)) ^ 2 =
          (((D.mapPoint h w.1.1 : D.Unmarked) : ℂ) - (D.mapPoint h w.1.2 : D.Unmarked)) ^ 2
        simp only [h1]
        rfl)
  exact ⟨F, hF, hFp, hFd, hFb⟩

variable {D}

/-- There is only one lift. -/
theorem IsLift.unique {h : D.homeoGroup} {F F' : D.Cover → D.Cover} (hF : D.IsLift h F)
    (hF' : D.IsLift h F') : F = F' :=
  Complex.LogPairCover.eq_of_proj_eq _ _ hF.1 hF'.1
    (fun x => (hF.2.1 x).trans (hF'.2.1 x).symm) hF.2.2.1 hF'.2.2.1
    (hF.2.2.2.trans hF'.2.2.2.symm)

/-- Lifts compose. -/
theorem IsLift.comp {h g : D.homeoGroup} {F G : D.Cover → D.Cover} (hF : D.IsLift h F)
    (hG : D.IsLift g G) : D.IsLift (h * g) (F ∘ G) := by
  refine ⟨hF.1.comp hG.1, fun x => ?_, fun a x => ?_, ?_⟩
  · show D.proj (F (G x)) = D.configMap (h * g) (D.proj x)
    rw [hF.2.1, hG.2.1]
    induction D.proj x using Quot.inductionOn with
    | _ w => rfl
  · show F (G (D.deck a x)) = D.deck a (F (G x))
    rw [hG.2.2.1, hF.2.2.1]
  · show F (G D.coverBase) = D.coverBase
    rw [hG.2.2.2, hF.2.2.2]

variable (D)

/-- The identity is the lift of the identity. -/
theorem isLift_one : D.IsLift 1 id := by
  refine ⟨continuous_id, fun x => ?_, fun _ _ => rfl, rfl⟩
  show D.proj x = D.configMap 1 (D.proj x)
  induction D.proj x using Quot.inductionOn with
  | _ w => rfl

/-- The lift that fixes the base point, as a map. -/
noncomputable def liftFun (h : D.homeoGroup) : D.Cover → D.Cover :=
  Classical.choose (D.exists_isLift h)

/-- The chosen map is the lift. -/
theorem isLift_liftFun (h : D.homeoGroup) : D.IsLift h (D.liftFun h) :=
  Classical.choose_spec (D.exists_isLift h)

/-- The lift to the covering that fixes the base point, as a homomorphism of groups. -/
noncomputable def lift : D.homeoGroup →* (D.Cover ≃ₜ D.Cover) where
  toFun h :=
    { toFun := D.liftFun h
      invFun := D.liftFun h⁻¹
      left_inv := congrFun (((D.isLift_liftFun h⁻¹).comp (D.isLift_liftFun h)).unique
        (by rw [inv_mul_cancel]; exact D.isLift_one))
      right_inv := congrFun (((D.isLift_liftFun h).comp (D.isLift_liftFun h⁻¹)).unique
        (by rw [mul_inv_cancel]; exact D.isLift_one))
      continuous_toFun := (D.isLift_liftFun h).1
      continuous_invFun := (D.isLift_liftFun h⁻¹).1 }
  map_one' := Homeomorph.ext (congrFun ((D.isLift_liftFun 1).unique D.isLift_one))
  map_mul' h g := Homeomorph.ext (congrFun ((D.isLift_liftFun (h * g)).unique
    ((D.isLift_liftFun h).comp (D.isLift_liftFun g))))

/-- The lift commutes with the covering transformations. -/
theorem lift_deck (h : D.homeoGroup) (a : Multiplicative (ℤ × ℤ)) (x : D.Cover) :
    D.lift h (D.deck a x) = D.deck a (D.lift h x) :=
  (D.isLift_liftFun h).2.2.1 a x

/-- The map that a self-map of the covering induces on its second homology. -/
noncomputable def homologyMap (R : Type) [CommRing R] (f : C(D.Cover, D.Cover)) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of D.Cover) →ₗ[R]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of D.Cover) :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) 2).obj (ModuleCat.of R R)).map
    (TopCat.ofHom f)).hom

/-- The identity induces the identity. -/
theorem homologyMap_id (R : Type) [CommRing R] : D.homologyMap R (ContinuousMap.id D.Cover) = LinearMap.id := by
  unfold homologyMap
  rw [show TopCat.ofHom (ContinuousMap.id D.Cover) = 𝟙 (TopCat.of D.Cover) from rfl,
    CategoryTheory.Functor.map_id]
  rfl

/-- A composite induces the composite. -/
theorem homologyMap_comp (R : Type) [CommRing R] (f g : C(D.Cover, D.Cover)) :
    D.homologyMap R (f.comp g) = D.homologyMap R f ∘ₗ D.homologyMap R g := by
  unfold homologyMap
  rw [show TopCat.ofHom (f.comp g) = TopCat.ofHom g ≫ TopCat.ofHom f from rfl,
    CategoryTheory.Functor.map_comp]
  rfl

/-- The covering group acting on the second homology of the covering. -/
noncomputable def deckRep (R : Type) [CommRing R] : Representation R (Multiplicative (ℤ × ℤ))
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) 2).obj (ModuleCat.of R R)).obj
      (TopCat.of D.Cover)) where
  toFun g := D.homologyMap R (D.deck g : D.Cover ≃ₜ D.Cover)
  map_one' := by
    have h : ((D.deck 1 : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) =
        ContinuousMap.id D.Cover := by
      rw [map_one]
      rfl
    rw [h, homologyMap_id]
    rfl
  map_mul' g g' := by
    have h : ((D.deck (g * g') : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) =
        ((D.deck g : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)).comp
          ((D.deck g' : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) := by
      rw [map_mul]
      rfl
    rw [h, homologyMap_comp]
    rfl

noncomputable section

/-- The second homology of the covering, a module over `ℤ[q^±1, t^±1]`, the group ring of the
covering group, with `q = (1, 0)` and `t = (0, 1)`. -/
def coverHomology : Type :=
  (D.deckRep ℤ).asModule
deriving AddCommGroup, Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

end

/-- The action of the homeomorphisms of the marked disc on the second homology of the covering,
by endomorphisms that are linear over the group ring. -/
noncomputable def liftHomologyEnd (R : Type) [CommRing R] : D.homeoGroup →*
    Module.End (MonoidAlgebra R (Multiplicative (ℤ × ℤ))) (D.deckRep R).asModule where
  toFun h := MonoidAlgebra.equivariantOfLinearOfComm (R := R) (M := Multiplicative (ℤ × ℤ))
    (V := (D.deckRep R).asModule) (W := (D.deckRep R).asModule)
    (show (D.deckRep R).asModule →ₗ[R] (D.deckRep R).asModule from
      D.homologyMap R (D.lift h : D.Cover ≃ₜ D.Cover))
    (fun g v => by
      have hc : ((D.lift h : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)).comp
          ((D.deck g : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) =
          ((D.deck g : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)).comp
            ((D.lift h : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) :=
        ContinuousMap.ext (D.lift_deck h g)
      have h' := congrArg (D.homologyMap R) hc
      rw [homologyMap_comp, homologyMap_comp] at h'
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact LinearMap.congr_fun h' v)
  map_one' := by
    ext v
    have h : ((D.lift 1 : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) =
        ContinuousMap.id D.Cover := by
      rw [map_one]
      rfl
    show D.homologyMap R (D.lift 1 : D.Cover ≃ₜ D.Cover) v = v
    rw [h, homologyMap_id]
    rfl
  map_mul' h g := by
    ext v
    have h' : ((D.lift (h * g) : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) =
        ((D.lift h : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)).comp
          ((D.lift g : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) := by
      rw [map_mul]
      rfl
    show D.homologyMap R (D.lift (h * g) : D.Cover ≃ₜ D.Cover) v = _
    rw [h', homologyMap_comp]
    rfl

/-- A homeomorphism isotopic to the identity through the group acts trivially on homology. -/
theorem liftHomologyEnd_eq_one (R : Type) [CommRing R] {h : D.homeoGroup}
    (hh : h ∈ Homeomorph.isotopicToOne D.homeoGroup) : D.liftHomologyEnd R h = 1 := by
  obtain ⟨F, hF0, hF1, hFmem⟩ :=
    Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hh).symm
  choose k hk hkF using hFmem
  let K : I → D.homeoGroup := fun s => ⟨k s, hk s⟩
  have hK0 : K 0 = 1 := Subtype.ext (Homeomorph.ext fun z => (hkF 0 z).trans (hF0 z))
  have hK1 : K 1 = h := Subtype.ext (Homeomorph.ext fun z => (hkF 1 z).trans (hF1 z))
  have hjoint : Continuous fun r : I × D.Config => D.configMap (K r.1) r.2 := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp ?_)
    have hpt : Continuous fun r : I × D.Unmarked => D.mapPoint (K r.1) r.2 := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_subtype_val.comp ((F.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk fun r => r.2.2.1))).congr ?_)
      exact fun r => (hkF r.1 _).symm
    exact ((hpt.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      (hpt.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
  obtain ⟨Φ, hΦ0, hΦ1, hΦdeck, hΦbase⟩ := Complex.LogPairCover.exists_homotopy_lift
    D.turnsAboutMarks D.turnsAboutEachOther
    ⟨fun r => D.configMap (K r.1) r.2, hjoint⟩
    (fun c => by
      show D.configMap (K 0) c = c
      rw [hK0]
      induction c using Quot.inductionOn with
      | _ w => rfl)
    (c₀ := D.configBase) (fun s => D.configMap_base (K s))
  have hlift : D.IsLift h fun x => Φ (1, x) := by
    refine ⟨Φ.continuous.comp (continuous_const.prodMk continuous_id), fun x => ?_, hΦdeck, hΦbase⟩
    rw [show D.proj (Φ (1, x)) = D.configMap (K 1) (D.proj x) from hΦ1 x, hK1]
  have hhom : (ContinuousMap.id D.Cover).Homotopic
      ((D.lift h : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover)) :=
    ⟨{ toContinuousMap := Φ
       map_zero_left := hΦ0
       map_one_left := congrFun (hlift.unique (D.isLift_liftFun h)) }⟩
  have heq : D.homologyMap R (D.lift h : D.Cover ≃ₜ D.Cover) =
      D.homologyMap R (ContinuousMap.id D.Cover) := by
    unfold homologyMap
    rw [AlgebraicTopology.singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of R R) 2
      (f := TopCat.ofHom (ContinuousMap.id D.Cover))
      (g := TopCat.ofHom ((D.lift h : D.Cover ≃ₜ D.Cover) : C(D.Cover, D.Cover))) hhom]
  ext v
  show D.homologyMap R (D.lift h : D.Cover ≃ₜ D.Cover) v = v
  rw [heq, homologyMap_id]
  rfl

/-- The Lawrence–Krammer representation of a marked disc: the homomorphism from its braid group,
the boundary-fixing homeomorphisms that preserve the marked points up to isotopy of the same
kind, to the automorphism group over `Λ = ℤ[q^±1, t^±1]` of the second homology of its covering
space `C̃`.  The class of a homeomorphism `h` goes to the automorphism induced by the lift of its
action on pairs of points that fixes the base point, above the pair `{d₁, d₂}`, and commutes with
the covering transformations.

See more: bigelow-braid-groups-linear p.1
See more: bigelow-braid-groups-linear p.2
See more: bigelow-braid-groups-linear p.2
Convention: an orientation of D enters none of the objects, so none is recorded; C̃ is the pull-back of exp × exp along the functions whose winding numbers are a and b, with principal logarithms at the base point, and is also taken for P = ∅, where it is not connected. -/
noncomputable def coverHomologyRep : D.BraidGroup →*
    LinearMap.GeneralLinearGroup (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) D.coverHomology :=
  QuotientGroup.lift (Homeomorph.isotopicToOne D.homeoGroup)
    (D.liftHomologyEnd ℤ).toHomUnits fun _ hh => Units.ext (D.liftHomologyEnd_eq_one ℤ hh)

end MarkedDisc

end Braid
