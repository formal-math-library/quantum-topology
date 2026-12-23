/-
The end of a gadget from heights, shifts and projections of its centre and its legs.
-/
import Canon.Lemmas.CassonGordon.Gadget.Centre
import Canon.Lemmas.CassonGordon.Gadget.End.Shift
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# The end of a gadget

On open invariant parts of the centre and of the legs, which agree along the arms, let a smooth
height, a smooth shift of it and a continuous projection to a space `B` be given, the orbits being
the points of one height and one projection.  Then the union of the parts is an open end of the
gadget, the product with the line of its level zero, which is a manifold covering `B` regularly
when it is compact.  The tails are closed, and the rest without the tips of the legs is compact
if compact sets cover what is below a height.

## Main definitions and results

* `CassonGordon.EndMaps`, `CassonGordon.EndMaps.IsOver`, `CassonGordon.EndMaps.endSet`.
* `CassonGordon.EndMaps.heightShift`, `CassonGordon.EndMaps.Section`.
* `CassonGordon.EndMaps.endEmbedding` with its properties.
* `CassonGordon.EndMaps.isQuotientCoveringMap_sectionProj`, `CassonGordon.EndMaps.isCompact_rest`.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G : Type} [CommGroup G] {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]

/-- Heights, shifts and projections to `B` on open parts of a centre and of its legs. -/
structure EndMaps (K : Centre L C) (B : Type) [TopologicalSpace B] where
  /-- The part of the centre. -/
  centreSet : Set C
  /-- The parts of the legs. -/
  legSet : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))
  /-- The height on the centre. -/
  centreHeight : C → ℝ
  /-- The heights on the legs. -/
  legHeight : Fin 3 → EuclideanSpace ℝ (Fin 4) → ℝ
  /-- The shift on the centre. -/
  centreShift : C → ℝ → C
  /-- The shifts on the legs. -/
  legShift : Fin 3 → EuclideanSpace ℝ (Fin 4) → ℝ → EuclideanSpace ℝ (Fin 4)
  /-- The projection on the centre. -/
  centreProj : C → B
  /-- The projections on the legs. -/
  legProj : Fin 3 → EuclideanSpace ℝ (Fin 4) → B
  /-- The part of the centre is open. -/
  isOpen_centreSet : IsOpen centreSet
  /-- The parts of the legs are open. -/
  isOpen_legSet : ∀ i, IsOpen (legSet i)
  /-- They lie in the legs. -/
  legSet_subset : ∀ i, legSet i ⊆ ((L i).points : Set (EuclideanSpace ℝ (Fin 4)))
  /-- The part of the centre is invariant. -/
  smul_mem : ∀ g : G, ∀ x ∈ centreSet, g • x ∈ centreSet
  /-- The parts of the legs are invariant. -/
  rot_mem : ∀ i h, ∀ v ∈ legSet i, (L i).rot h v ∈ legSet i
  /-- The shift stays in the centre part. -/
  centreShift_mem : ∀ x ∈ centreSet, ∀ s, centreShift x s ∈ centreSet
  /-- The shifts stay in the leg parts. -/
  legShift_mem : ∀ i, ∀ v ∈ legSet i, ∀ s, legShift i v s ∈ legSet i
  /-- The height is smooth. -/
  contMDiffOn_centreHeight : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ centreHeight centreSet
  /-- The heights are smooth. -/
  contDiffOn_legHeight : ∀ i, ContDiffOn ℝ ∞ (legHeight i) (legSet i)
  /-- The shift is smooth. -/
  contMDiffOn_centreShift : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
    (fun a : C × ℝ => centreShift a.1 a.2) (centreSet ×ˢ univ)
  /-- The shifts are smooth. -/
  contDiffOn_legShift : ∀ i, ContDiffOn ℝ ∞
    (fun a : EuclideanSpace ℝ (Fin 4) × ℝ => legShift i a.1 a.2) (legSet i ×ˢ univ)
  /-- The projection is continuous. -/
  continuousOn_centreProj : ContinuousOn centreProj centreSet
  /-- The projections are continuous. -/
  continuousOn_legProj : ∀ i, ContinuousOn (legProj i) (legSet i)
  /-- The data on the centre are equivariant. -/
  smul_eq : ∀ g : G, ∀ x ∈ centreSet, centreHeight (g • x) = centreHeight x ∧
    centreProj (g • x) = centreProj x ∧ ∀ s, centreShift (g • x) s = g • centreShift x s
  /-- The data on the legs are equivariant. -/
  rot_eq : ∀ i h, ∀ v ∈ legSet i, legHeight i ((L i).rot h v) = legHeight i v ∧
    legProj i ((L i).rot h v) = legProj i v ∧
      ∀ s, legShift i ((L i).rot h v) s = (L i).rot h (legShift i v s)
  /-- The laws of the shift on the centre. -/
  centreShift_eq : ∀ x ∈ centreSet, centreShift x (centreHeight x) = x ∧ ∀ s,
    centreHeight (centreShift x s) = s ∧ centreProj (centreShift x s) = centreProj x ∧
      ∀ s', centreShift (centreShift x s) s' = centreShift x s'
  /-- The laws of the shifts on the legs. -/
  legShift_eq : ∀ i, ∀ v ∈ legSet i, legShift i v (legHeight i v) = v ∧ ∀ s,
    legHeight i (legShift i v s) = s ∧ legProj i (legShift i v s) = legProj i v ∧
      ∀ s', legShift i (legShift i v s) s' = legShift i v s'
  /-- Points of one height and projection in the centre form an orbit. -/
  exists_smul_of_eq : ∀ x ∈ centreSet, ∀ y ∈ centreSet, centreHeight x = centreHeight y →
    centreProj x = centreProj y → ∃ g : G, g • x = y
  /-- So do those in the legs, and they lie in one leg. -/
  exists_rot_of_eq : ∀ i j, ∀ v ∈ legSet i, ∀ w ∈ legSet j, legHeight i v = legHeight j w →
    legProj i v = legProj j w → i = j ∧ ∃ h, (L i).rot h v = w
  /-- A leg meets the centre only from the region. -/
  mem_region_of_eq : ∀ i, ∀ x ∈ centreSet, ∀ v ∈ legSet i, centreHeight x = legHeight i v →
    centreProj x = legProj i v → v ∈ Leg.region
  /-- On the region a part of a leg is the part of the centre. -/
  arm_mem_iff : ∀ i, ∀ v ∈ Leg.region, K.arm i v ∈ centreSet ↔ v ∈ legSet i
  /-- The data agree there. -/
  arm_eq : ∀ i, ∀ v ∈ Leg.region, v ∈ legSet i → centreHeight (K.arm i v) = legHeight i v ∧
    centreProj (K.arm i v) = legProj i v ∧
      ∀ s, legShift i v s ∈ Leg.region ∧ K.arm i (legShift i v s) = centreShift (K.arm i v) s
  /-- Together the projections are onto. -/
  exists_proj_eq : ∀ b, (∃ x ∈ centreSet, centreProj x = b) ∨ ∃ i, ∃ v ∈ legSet i, legProj i v = b
  /-- The tails are closed in the centre. -/
  isClosed_centre_tail : ∀ t : ℝ, IsClosed {x | x ∈ centreSet ∧ t ≤ centreHeight x}
  /-- The tails are closed in the legs. -/
  isClosed_leg_tail : ∀ i (t : ℝ), IsClosed
    {v : (L i).Plane | (v : EuclideanSpace ℝ (Fin 4)) ∈ legSet i ∧ t ≤ legHeight i v}

namespace EndMaps

variable {K : Centre L C} {B : Type} [TopologicalSpace B] (D : EndMaps K B)
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction G W] (Γ : Gadget K W)

/-- The height, the projection and the line of shifts of a point of the centre part. -/
def centreValue (x : C) : ℝ × B × (ℝ → W) :=
  (D.centreHeight x, D.centreProj x, fun s => Γ.centre (D.centreShift x s))

/-- The height, the projection and the line of shifts of a point of a leg part. -/
def legValue (i : Fin 3) (g : G) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ D.legSet i) :
    ℝ × B × (ℝ → W) :=
  (D.legHeight i v, D.legProj i v, fun s => Γ.leg i (inducedClass (L i).char g
    ⟨D.legShift i v s, D.legSet_subset i (D.legShift_mem i v hv s)⟩))

/-- The points of the gadget with given height, projection and line of shifts. -/
def IsOver (p : W) (a : ℝ × B × (ℝ → W)) : Prop :=
  (∃ x ∈ D.centreSet, Γ.centre x = p ∧ D.centreValue Γ x = a) ∨
    ∃ (i : Fin 3) (g : G) (v : (L i).Plane) (hv : (v : EuclideanSpace ℝ (Fin 4)) ∈ D.legSet i),
      Γ.leg i (inducedClass (L i).char g v) = p ∧ D.legValue Γ i g hv = a

variable {D Γ}

/-- A point of a leg part in the centre comes from the part of the centre, with the same values. -/
theorem mem_of_leg_eq_centre {i : Fin 3} {g : G} {v : (L i).Plane} {x : C}
    (hv : (v : EuclideanSpace ℝ (Fin 4)) ∈ D.legSet i)
    (h : Γ.leg i (inducedClass (L i).char g v) = Γ.centre x) :
    x ∈ D.centreSet ∧ D.centreValue Γ x = D.legValue Γ i g hv := by
  obtain ⟨hr, rfl⟩ := (Γ.leg_eq_centre_iff i g v x).1 h
  have hmem := (D.arm_mem_iff i v hr).2 hv
  obtain ⟨h1, h2, h3⟩ := D.arm_eq i v hr hv
  obtain ⟨e1, e2, e3⟩ := D.smul_eq g _ hmem
  refine ⟨D.smul_mem g _ hmem, ?_⟩
  unfold centreValue legValue
  refine Prod.ext (e1.trans h1) (Prod.ext (e2.trans h2) (funext fun s => ?_))
  show Γ.centre (D.centreShift (g • K.arm i v) s) = _
  rw [e3 s, ← (h3 s).2]
  exact ((Γ.leg_eq_centre_iff i g
    ⟨D.legShift i v s, D.legSet_subset i (D.legShift_mem i v hv s)⟩ _).2 ⟨(h3 s).1, rfl⟩).symm

/-- Two classes of leg parts which are equal have the same values. -/
theorem legValue_eq_of_leg_eq {i j : Fin 3} {g g' : G} {v : (L i).Plane} {w : (L j).Plane}
    (hw : (w : EuclideanSpace ℝ (Fin 4)) ∈ D.legSet j)
    (h : Γ.leg i (inducedClass (L i).char g v) = Γ.leg j (inducedClass (L j).char g' w)) :
    ∃ hv : (v : EuclideanSpace ℝ (Fin 4)) ∈ D.legSet i,
      D.legValue Γ i g hv = D.legValue Γ j g' hw := by
  obtain rfl : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (Γ.disjoint_leg i j hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
  obtain ⟨a, ha, rfl⟩ := inducedClass_eq_iff.1 ((Γ.isOpenEmbedding_leg i).injective h)
  obtain ⟨e1, e2, e3⟩ := D.rot_eq i a _ hw
  refine ⟨D.rot_mem i a _ hw, Prod.ext e1 (Prod.ext e2 (funext fun s => ?_))⟩
  refine congrArg (Γ.leg i) (inducedClass_eq_iff.2 ⟨a, ha, Subtype.ext ?_⟩)
  exact (e3 s).symm

/-- A point of a leg over values. -/
theorem exists_legValue_of_isOver {i : Fin 3} {g : G} {v : (L i).Plane} {a : ℝ × B × (ℝ → W)}
    (h : D.IsOver Γ (Γ.leg i (inducedClass (L i).char g v)) a) :
    ∃ hv : (v : EuclideanSpace ℝ (Fin 4)) ∈ D.legSet i, D.legValue Γ i g hv = a := by
  rcases h with ⟨x, hx, hxp, rfl⟩ | ⟨j, g', w, hw, hwp, rfl⟩
  · obtain ⟨hr, rfl⟩ := (Γ.leg_eq_centre_iff i g v x).1 hxp.symm
    have hmem : K.arm i v ∈ D.centreSet := by
      simpa using D.smul_mem g⁻¹ _ hx
    have hv := (D.arm_mem_iff i v hr).1 hmem
    exact ⟨hv, (mem_of_leg_eq_centre hv hxp.symm).2.symm⟩
  · exact legValue_eq_of_leg_eq hw hwp.symm

/-- A point of the centre over values. -/
theorem centreValue_of_isOver {x : C} {a : ℝ × B × (ℝ → W)} (h : D.IsOver Γ (Γ.centre x) a) :
    x ∈ D.centreSet ∧ D.centreValue Γ x = a := by
  rcases h with ⟨y, hy, hyp, rfl⟩ | ⟨i, g, v, hv, hvp, rfl⟩
  · obtain rfl := Γ.isOpenEmbedding_centre.injective hyp
    exact ⟨hy, rfl⟩
  · exact mem_of_leg_eq_centre hv hvp

/-- The values of a point are unique. -/
theorem IsOver.unique {p : W} {a a' : ℝ × B × (ℝ → W)} (h : D.IsOver Γ p a)
    (h' : D.IsOver Γ p a') : a = a' := by
  rcases h with ⟨x, -, rfl, rfl⟩ | ⟨i, g, v, hv, rfl, rfl⟩
  · exact (centreValue_of_isOver h').2
  · exact (exists_legValue_of_isOver h').2

/-- The line of shifts goes through the point. -/
theorem IsOver.line_height {p : W} {a : ℝ × B × (ℝ → W)} (h : D.IsOver Γ p a) :
    a.2.2 a.1 = p := by
  rcases h with ⟨x, hx, rfl, rfl⟩ | ⟨i, g, v, hv, rfl, rfl⟩
  · exact congrArg _ (D.centreShift_eq x hx).1
  · exact congrArg (Γ.leg i) (congrArg _ (Subtype.ext (D.legShift_eq i v hv).1))

/-- The values of a shifted point. -/
theorem IsOver.shift {p : W} {a : ℝ × B × (ℝ → W)} (h : D.IsOver Γ p a) (s : ℝ) :
    D.IsOver Γ (a.2.2 s) (s, a.2) := by
  rcases h with ⟨x, hx, rfl, rfl⟩ | ⟨i, g, v, hv, rfl, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := (D.centreShift_eq x hx).2 s
    exact Or.inl ⟨_, D.centreShift_mem x hx s, rfl,
      Prod.ext h1 (Prod.ext h2 (funext fun s' => congrArg _ (h3 s')))⟩
  · obtain ⟨h1, h2, h3⟩ := (D.legShift_eq i v hv).2 s
    exact Or.inr ⟨i, g, _, D.legShift_mem i v hv s, rfl, Prod.ext h1 (Prod.ext h2
      (funext fun s' => congrArg (Γ.leg i) (congrArg _ (Subtype.ext (h3 s')))))⟩

/-- The values of a translate. -/
theorem IsOver.smul {p : W} {a : ℝ × B × (ℝ → W)} (h : D.IsOver Γ p a) (g : G) :
    D.IsOver Γ (g • p) (a.1, a.2.1, fun s => g • a.2.2 s) := by
  rcases h with ⟨x, hx, rfl, rfl⟩ | ⟨i, g', v, hv, rfl, rfl⟩
  · obtain ⟨e1, e2, e3⟩ := D.smul_eq g x hx
    exact Or.inl ⟨g • x, D.smul_mem g x hx, Γ.centre_smul g x,
      Prod.ext e1 (Prod.ext e2 (funext fun s =>
        (congrArg _ (e3 s)).trans (Γ.centre_smul g _)))⟩
  · exact Or.inr ⟨i, g * g', v, hv, by rw [← smul_inducedClass, Γ.leg_smul],
      Prod.ext rfl (Prod.ext rfl (funext fun s =>
        (congrArg (Γ.leg i) (smul_inducedClass g g' _).symm).trans (Γ.leg_smul i g _)))⟩

/-- A set of the gadget is open if it is open in the centre and in every class of a leg. -/
theorem isOpen_of_preimages {S : Set W} (h₀ : IsOpen (Γ.centre ⁻¹' S))
    (h : ∀ i g, IsOpen {v : (L i).Plane | Γ.leg i (inducedClass (L i).char g v) ∈ S}) :
    IsOpen S := by
  refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
  rcases Γ.exists_eq p with ⟨x, rfl⟩ | ⟨i, q, rfl⟩
  · exact ⟨Γ.centre '' (Γ.centre ⁻¹' S), image_preimage_subset _ _,
      Γ.isOpenEmbedding_centre.isOpenMap _ h₀, x, hp, rfl⟩
  · obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq q
    exact ⟨_, by rintro _ ⟨v, hv, rfl⟩; exact hv,
      (Γ.isLocalDiffeomorph_leg i g).isLocalHomeomorph.isOpenMap _ (h i g), v, hp, rfl⟩

variable (D Γ)

/-- The end as an open set of the gadget. -/
def endSet : TopologicalSpace.Opens W :=
  ⟨{p | ∃ a, D.IsOver Γ p a}, by
    refine isOpen_of_preimages (Γ := Γ) ?_ fun i g => ?_
    · convert D.isOpen_centreSet using 1
      ext x
      exact ⟨fun ⟨_, h⟩ => (centreValue_of_isOver h).1, fun h => ⟨_, Or.inl ⟨x, h, rfl, rfl⟩⟩⟩
    · convert (D.isOpen_legSet i).preimage continuous_subtype_val using 1
      ext v
      exact ⟨fun ⟨_, h⟩ => (exists_legValue_of_isOver h).1,
        fun h => ⟨_, Or.inr ⟨i, g, v, h, rfl, rfl⟩⟩⟩⟩

variable [Nonempty B] [Nonempty W]

/-- The values of a point of the end, arbitrary off it. -/
def value (p : W) : ℝ × B × (ℝ → W) := Classical.epsilon (D.IsOver Γ p)

variable {D Γ}

/-- The values of a point. -/
theorem value_eq {p : W} {a : ℝ × B × (ℝ → W)} (h : D.IsOver Γ p a) : D.value Γ p = a :=
  IsOver.unique (Classical.epsilon_spec (p := D.IsOver Γ p) ⟨a, h⟩) h

/-- A point of the end has its values. -/
theorem isOver_value {p : W} (hp : p ∈ D.endSet Γ) : D.IsOver Γ p (D.value Γ p) :=
  Classical.epsilon_spec (p := D.IsOver Γ p) hp

variable (D Γ)

/-- The height is smooth on the end. -/
theorem contMDiffAt_height {p : W} (hp : p ∈ D.endSet Γ) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => (D.value Γ p).1) p := by
  obtain ⟨a, ⟨x, hx, rfl, -⟩ | ⟨i, g, v, hv, rfl, -⟩⟩ := hp
  · refine (Γ.isLocalDiffeomorph_centre x).contMDiffAt_comp_iff.1 ?_
    refine ((D.contMDiffOn_centreHeight x hx).contMDiffAt
      (D.isOpen_centreSet.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [D.isOpen_centreSet.mem_nhds hx] with y hy
    exact congrArg Prod.fst (value_eq (Or.inl ⟨y, hy, rfl, rfl⟩))
  · refine ((Γ.isLocalDiffeomorph_leg i g) v).contMDiffAt_comp_iff.1 ?_
    refine (((D.contDiffOn_legHeight i _ hv).contDiffAt
      ((D.isOpen_legSet i).mem_nhds hv)).contMDiffAt.comp v
      contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [((D.isOpen_legSet i).preimage continuous_subtype_val).mem_nhds hv] with w hw
    exact congrArg Prod.fst (value_eq (Or.inr ⟨i, g, w, hw, rfl, rfl⟩))

/-- The shift is smooth on the end. -/
theorem contMDiffAt_shift {p : W} (hp : p ∈ D.endSet Γ) (s : ℝ) :
    ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (fun a : W × ℝ => (D.value Γ a.1).2.2 a.2) (p, s) := by
  obtain ⟨a, ⟨x, hx, rfl, -⟩ | ⟨i, g, v, hv, rfl, -⟩⟩ := hp
  · have hd := (Γ.isLocalDiffeomorph_centre x).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s)
    refine hd.contMDiffAt_comp_iff.1 ?_
    have hN : D.centreSet ×ˢ univ ∈ 𝓝 (x, s) :=
      (D.isOpen_centreSet.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩
    refine ((Γ.isLocalDiffeomorph_centre.contMDiff _).comp (x, s)
      ((D.contMDiffOn_centreShift (x, s) ⟨hx, trivial⟩).contMDiffAt hN)).congr_of_eventuallyEq ?_
    filter_upwards [hN] with y hy
    exact congrArg (fun a : ℝ × B × (ℝ → W) => a.2.2 y.2)
      (value_eq (Or.inl ⟨y.1, hy.1, rfl, rfl⟩))
  · have hd := ((Γ.isLocalDiffeomorph_leg i g) v).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s)
    refine hd.contMDiffAt_comp_iff.1 ?_
    let O : TopologicalSpace.Opens ((L i).Plane × ℝ) :=
      ⟨(Subtype.val ⁻¹' D.legSet i) ×ˢ univ,
        ((D.isOpen_legSet i).preimage continuous_subtype_val).prod isOpen_univ⟩
    let F : O → (L i).Plane := fun a => ⟨D.legShift i a.1.1.1 a.1.2,
      D.legSet_subset i (D.legShift_mem i _ a.2.1 _)⟩
    let vs : O := ⟨(v, s), hv, trivial⟩
    have hF : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ F := by
      refine (ContMDiff.subtypeVal_comp_iff _ F).1 fun a => ?_
      have h1 : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℝ) ∞
          (fun a : O => ((a.1.1 : EuclideanSpace ℝ (Fin 4)), a.1.2)) a :=
        ((contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_subtype_val)).prodMk_space
          (contMDiff_snd.comp contMDiff_subtype_val)) a
      have hmem : ((a.1.1 : EuclideanSpace ℝ (Fin 4)), a.1.2) ∈ D.legSet i ×ˢ univ :=
        ⟨a.2.1, trivial⟩
      exact ((D.contDiffOn_legShift i _ hmem).contDiffAt
        (((D.isOpen_legSet i).prod isOpen_univ).mem_nhds hmem)).contMDiffAt.comp
          (g := fun b : EuclideanSpace ℝ (Fin 4) × ℝ => D.legShift i b.1 b.2) a h1
    refine ((isLocalDiffeomorph_subtype_val O vs).contMDiffAt_comp_iff).1 ?_
    refine ((((Γ.isLocalDiffeomorph_leg i g).contMDiff).comp hF) vs).congr_of_eventuallyEq
      (Eventually.of_forall fun a => ?_)
    exact congrArg (fun b : ℝ × B × (ℝ → W) => b.2.2 a.1.2)
      (value_eq (Or.inr ⟨i, g, a.1.1, a.2.1, rfl, rfl⟩))

/-- The height and the shift of the end. -/
def heightShift : HeightShift (D.endSet Γ) where
  height p := (D.value Γ p).1
  shift p s := ⟨(D.value Γ p).2.2 s, _, (isOver_value p.2).shift s⟩
  contMDiff_height p := (D.contMDiffAt_height Γ p.2).comp p contMDiff_subtype_val.contMDiffAt
  contMDiff_shift := (ContMDiff.subtypeVal_comp_iff _ _).1 fun a => by
    exact ContMDiffAt.comp (g := fun b : W × ℝ => (D.value Γ b.1).2.2 b.2)
      (f := fun b : D.endSet Γ × ℝ => ((b.1 : W), b.2)) a (D.contMDiffAt_shift Γ a.1.2 a.2)
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd) a)
  height_shift p s := congrArg Prod.fst (value_eq ((isOver_value p.2).shift s))
  shift_shift p s s' := Subtype.ext (by
    show (D.value Γ ((D.value Γ (p : W)).2.2 s)).2.2 s' = _
    rw [value_eq ((isOver_value p.2).shift s)])
  shift_height p := Subtype.ext (isOver_value p.2).line_height

/-- The action on the end. -/
instance endAction : MulAction G (D.endSet Γ) where
  smul g p := ⟨g • (p : W), p.2.elim fun _ ha => ⟨_, ha.smul g⟩⟩
  one_smul p := Subtype.ext (one_smul G (p : W))
  mul_smul g g' p := Subtype.ext (mul_smul g g' (p : W))

/-- The level zero of the end. -/
abbrev Section : Type := (D.heightShift Γ).Level

/-- A point of the section has height zero. -/
theorem isOver_section (y : D.Section Γ) :
    D.IsOver Γ ((y : D.endSet Γ) : W) (0, (D.value Γ ((y : D.endSet Γ) : W)).2) := by
  have h := isOver_value (D := D) (y : D.endSet Γ).2
  rwa [← Prod.mk.eta (p := D.value Γ _),
    show (D.value Γ ((y : D.endSet Γ) : W)).1 = 0 from y.2 0] at h

/-- The action on the section. -/
instance sectionAction : MulAction G (D.Section Γ) where
  smul g y := ⟨g • (y : D.endSet Γ), fun _ =>
    congrArg Prod.fst (value_eq ((D.isOver_section Γ y).smul g))⟩
  one_smul y := Subtype.ext (one_smul G (y : D.endSet Γ))
  mul_smul g g' y := Subtype.ext (mul_smul g g' (y : D.endSet Γ))

/-- The projection of the section. -/
def sectionProj : C(D.Section Γ, B) :=
  ⟨fun y => (D.value Γ ((y : D.endSet Γ) : W)).2.1, continuous_iff_continuousAt.2 fun y => by
    refine ContinuousAt.comp' (g := fun p : W => (D.value Γ p).2.1) ?_
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    obtain ⟨a, ⟨x, hx, hxp, -⟩ | ⟨i, g, v, hv, hvp, -⟩⟩ := (y : D.endSet Γ).2
    · rw [← hxp]
      refine Γ.isOpenEmbedding_centre.continuousAt_iff.1 ?_
      refine (D.continuousOn_centreProj.continuousAt (D.isOpen_centreSet.mem_nhds hx)).congr ?_
      filter_upwards [D.isOpen_centreSet.mem_nhds hx] with z hz
      exact (congrArg (fun a : ℝ × B × (ℝ → W) => a.2.1)
        (value_eq (Or.inl ⟨z, hz, rfl, rfl⟩))).symm
    · have hmap : map (Γ.leg i ∘ inducedClass (L i).char g) (𝓝 v) =
          𝓝 (Γ.leg i (inducedClass (L i).char g v)) :=
        (Γ.isLocalDiffeomorph_leg i g).isLocalHomeomorph.map_nhds_eq v
      rw [← hvp, ContinuousAt, ← hmap, tendsto_map'_iff]
      have h0 : (D.value Γ (Γ.leg i (inducedClass (L i).char g v))).2.1 = D.legProj i v :=
        congrArg (fun a : ℝ × B × (ℝ → W) => a.2.1) (value_eq (Or.inr ⟨i, g, v, hv, rfl, rfl⟩))
      rw [h0]
      refine (((D.continuousOn_legProj i).continuousAt ((D.isOpen_legSet i).mem_nhds hv)).comp
        continuous_subtype_val.continuousAt).congr' ?_
      filter_upwards [((D.isOpen_legSet i).preimage continuous_subtype_val).mem_nhds hv] with z hz
      exact (congrArg (fun a : ℝ × B × (ℝ → W) => a.2.1)
        (value_eq (Or.inr ⟨i, g, z, hz, rfl, rfl⟩))).symm⟩

omit [Nonempty B] [Nonempty W] in
/-- **Points of one height and projection form one orbit.** -/
theorem exists_smul_eq_of_isOver {p p' : W} {a a' : ℝ × B × (ℝ → W)} (h : D.IsOver Γ p a)
    (h' : D.IsOver Γ p' a') (ht : a.1 = a'.1) (hb : a.2.1 = a'.2.1) : ∃ g : G, g • p = p' := by
  have hmix : ∀ {x : C} {i : Fin 3} {g : G} {v : (L i).Plane}, x ∈ D.centreSet →
      (v : EuclideanSpace ℝ (Fin 4)) ∈ D.legSet i → D.centreHeight x = D.legHeight i v →
      D.centreProj x = D.legProj i v →
      ∃ c : G, c • Γ.centre x = Γ.leg i (inducedClass (L i).char g v) := by
    intro x i g v hx hv e1 e2
    have hr := D.mem_region_of_eq i x hx v hv e1 e2
    obtain ⟨f1, f2, -⟩ := D.arm_eq i v hr hv
    obtain ⟨c, hc⟩ := D.exists_smul_of_eq x hx _ ((D.arm_mem_iff i v hr).2 hv)
      (e1.trans f1.symm) (e2.trans f2.symm)
    refine ⟨g * c, ?_⟩
    rw [← Γ.centre_smul, mul_smul, hc]
    exact ((Γ.leg_eq_centre_iff i g v _).2 ⟨hr, rfl⟩).symm
  rcases h with ⟨x, hx, rfl, rfl⟩ | ⟨i, g, v, hv, rfl, rfl⟩ <;>
    rcases h' with ⟨y, hy, rfl, rfl⟩ | ⟨j, g', w, hw, rfl, rfl⟩
  · obtain ⟨c, rfl⟩ := D.exists_smul_of_eq x hx y hy ht hb
    exact ⟨c, (Γ.centre_smul c x).symm⟩
  · exact hmix hx hw ht hb
  · obtain ⟨c, hc⟩ := hmix (g := g) hy hv ht.symm hb.symm
    exact ⟨c⁻¹, by rw [← hc, inv_smul_smul]⟩
  · obtain ⟨rfl, c, hc⟩ := D.exists_rot_of_eq i j v hv w hw ht hb
    have hvw : w = c • v := Subtype.ext hc.symm
    refine ⟨g' * (L i).char c * g⁻¹, ?_⟩
    rw [← Γ.leg_smul, smul_inducedClass, inv_mul_cancel_right]
    refine congrArg _ (inducedClass_eq_iff.2 ⟨c⁻¹, ?_, ?_⟩)
    · rw [map_inv, inv_inv]
    · rw [hvw, inv_smul_smul]

/-- The projection of the section is onto. -/
theorem surjective_sectionProj : Surjective (D.sectionProj Γ) := fun b => by
  have key : ∀ {p : W} {a : ℝ × B × (ℝ → W)}, D.IsOver Γ p a → a.2.1 = b →
      ∃ y, D.sectionProj Γ y = b := fun {p a} ha hab =>
    ⟨⟨⟨a.2.2 0, _, ha.shift 0⟩, fun _ => congrArg Prod.fst (value_eq (ha.shift 0))⟩,
      (congrArg (fun c : ℝ × B × (ℝ → W) => c.2.1) (value_eq (ha.shift 0))).trans hab⟩
  rcases D.exists_proj_eq b with ⟨x, hx, rfl⟩ | ⟨i, v, hv, rfl⟩
  · exact key (Or.inl ⟨x, hx, rfl, rfl⟩) rfl
  · exact key (Or.inr ⟨i, 1, ⟨v, D.legSet_subset i hv⟩, hv, rfl, rfl⟩) rfl

/-- **The section covers `B` regularly.** -/
theorem isQuotientCoveringMap_sectionProj [Finite G] [T2Space W] [ContinuousConstSMul G W]
    [T2Space B] [CompactSpace (D.Section Γ)] :
    IsQuotientCoveringMap (D.sectionProj Γ) G := by
  have : ContinuousConstSMul G (D.Section Γ) :=
    ⟨fun g => (((continuous_const_smul g).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  refine IsQuotientCoveringMap.of_free_finite
    ((D.sectionProj Γ).continuous.isClosedMap.isQuotientMap (D.sectionProj Γ).continuous
      (D.surjective_sectionProj Γ)) (fun {y y'} => ⟨fun h => ?_, ?_⟩)
    fun g y h => Γ.free g _ (congrArg (fun z : D.Section Γ => ((z : D.endSet Γ) : W)) h)
  · obtain ⟨g, hg⟩ := D.exists_smul_eq_of_isOver Γ (D.isOver_section Γ y')
      (D.isOver_section Γ y) rfl h.symm
    exact ⟨g, Subtype.ext (Subtype.ext hg)⟩
  · rintro ⟨g, rfl⟩
    show (D.value Γ (g • ((y' : D.endSet Γ) : W))).2.1 = _
    rw [value_eq ((D.isOver_section Γ y').smul g)]
    rfl

/-- The charts of the section. -/
@[instance_reducible]
def sectionChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (D.Section Γ) :=
  (D.heightShift Γ).chartedSpace

/-- The action on the section is smooth. -/
theorem contMDiff_smul_section (g : G) :
    letI := D.sectionChartedSpace Γ
    ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : D.Section Γ → D.Section Γ) := by
  refine (D.heightShift Γ).contMDiff_map (f := (g • ·)) ?_ fun _ => rfl
  exact (ContMDiff.subtypeVal_comp_iff _ _).1
    ((Γ.contMDiff_smul g).comp contMDiff_subtype_val)

/-- The end embedded in the gadget. -/
def endEmbedding (a : D.Section Γ × ℝ) : W :=
  ((D.heightShift Γ).shift (a.1 : D.endSet Γ) a.2 : W)

/-- The values of a point of the embedded end. -/
theorem isOver_endEmbedding (a : D.Section Γ × ℝ) :
    D.IsOver Γ (D.endEmbedding Γ a) (a.2, (D.value Γ ((a.1 : D.endSet Γ) : W)).2) :=
  (isOver_value (a.1 : D.endSet Γ).2).shift a.2

/-- The end is openly embedded. -/
theorem isOpenEmbedding_endEmbedding : IsOpenEmbedding (D.endEmbedding Γ) :=
  letI := D.sectionChartedSpace Γ
  (D.endSet Γ).2.isOpenEmbedding_subtypeVal.comp
    (D.heightShift Γ).diffeomorph.toHomeomorph.isOpenEmbedding

/-- The embedding of the end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endEmbedding :
    letI := D.sectionChartedSpace Γ
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (D.endEmbedding Γ) :=
  letI := D.sectionChartedSpace Γ
  fun a => IsLocalDiffeomorphAt.comp (𝓡 4) _
    ((D.heightShift Γ).diffeomorph.isLocalDiffeomorph a) (isLocalDiffeomorph_subtype_val _ _)

/-- The embedding of the end is equivariant. -/
theorem endEmbedding_smul (g : G) (y : D.Section Γ) (s : ℝ) :
    D.endEmbedding Γ (g • y, s) = g • D.endEmbedding Γ (y, s) :=
  congrArg (fun a : ℝ × B × (ℝ → W) => a.2.2 s) (value_eq ((D.isOver_section Γ y).smul g))

/-- The parts of the embedded end over sets of heights. -/
theorem image_endEmbedding (S : Set ℝ) :
    D.endEmbedding Γ '' (univ ×ˢ S) = {p | ∃ a, D.IsOver Γ p a ∧ a.1 ∈ S} := by
  letI := D.sectionChartedSpace Γ
  ext p
  constructor
  · rintro ⟨a, ⟨-, hs⟩, rfl⟩
    exact ⟨_, D.isOver_endEmbedding Γ a, hs⟩
  · rintro ⟨a, ha, haS⟩
    obtain ⟨c, hc⟩ := (D.heightShift Γ).diffeomorph.surjective ⟨p, a, ha⟩
    have hcp : D.endEmbedding Γ c = p := congrArg Subtype.val hc
    refine ⟨c, ⟨trivial, ?_⟩, hcp⟩
    rwa [← congrArg Prod.fst ((hcp ▸ D.isOver_endEmbedding Γ c).unique ha)] at haS

omit [Nonempty B] [Nonempty W] in
/-- The tails are closed. -/
theorem isClosed_tail (t : ℝ) : IsClosed {p : W | ∃ a, D.IsOver Γ p a ∧ t ≤ a.1} := by
  refine ⟨isOpen_of_preimages (Γ := Γ) ?_ fun i g => ?_⟩
  · convert (D.isClosed_centre_tail t).isOpen_compl using 1
    ext x
    refine not_congr ⟨fun ⟨a, ha, ht⟩ => ?_, fun ⟨hx, ht⟩ => ⟨_, Or.inl ⟨x, hx, rfl, rfl⟩, ht⟩⟩
    obtain ⟨hx, rfl⟩ := centreValue_of_isOver ha
    exact ⟨hx, ht⟩
  · convert (D.isClosed_leg_tail i t).isOpen_compl using 1
    ext v
    refine not_congr ⟨fun ⟨a, ha, ht⟩ => ?_,
      fun ⟨hv, ht⟩ => ⟨_, Or.inr ⟨i, g, v, hv, rfl, rfl⟩, ht⟩⟩
    obtain ⟨hv, rfl⟩ := exists_legValue_of_isOver ha
    exact ⟨hv, ht⟩

/-- The closed tails of the embedded end. -/
theorem isClosed_image_Ici (t : ℝ) : IsClosed (D.endEmbedding Γ '' (univ ×ˢ Ici t)) := by
  rw [D.image_endEmbedding]
  exact D.isClosed_tail Γ t

omit [Nonempty B] [Nonempty W] in
/-- The translates of open sets in the legs. -/
theorem isOpen_tips (U : ∀ i, Set (L i).Plane) (hU : ∀ i, IsOpen (U i)) :
    IsOpen (⋃ i, ⋃ g : G, (fun v => Γ.leg i (inducedClass (L i).char g v)) '' U i) :=
  isOpen_iUnion fun i => isOpen_iUnion fun g =>
    (Γ.isLocalDiffeomorph_leg i g).isLocalHomeomorph.isOpenMap _ (hU i)

/-- **The rest of the gadget is compact**, off open sets `U i` of the legs, when compact sets of
the centre and the legs cover what is below a height. -/
theorem isCompact_rest [Finite G] [ContinuousConstSMul G W] (t : ℝ)
    (U : ∀ i, Set (L i).Plane) (hU : ∀ i, IsOpen (U i))
    (K₀ : Set C) (hK₀ : IsCompact K₀) (K₁ : ∀ i, Set (L i).Plane) (hK₁ : ∀ i, IsCompact (K₁ i))
    (hC : ∀ x : C, x ∈ K₀ ∨ (x ∈ D.centreSet ∧ t < D.centreHeight x) ∨
      ∃ (i : Fin 3) (g : G), ∃ v : (L i).Plane,
        (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region ∧ g • K.arm i v = x ∧ (v ∈ K₁ i ∨ v ∈ U i))
    (hL : ∀ i (v : (L i).Plane), v ∈ K₁ i ∨ v ∈ U i ∨
      ((v : EuclideanSpace ℝ (Fin 4)) ∈ D.legSet i ∧ t < D.legHeight i v) ∨
      ((v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region ∧ K.arm i v ∈ K₀)) :
    IsCompact (D.endEmbedding Γ '' (univ ×ˢ Ioi t) ∪
      ⋃ i, ⋃ g : G, (fun v => Γ.leg i (inducedClass (L i).char g v)) '' U i)ᶜ := by
  letI := D.sectionChartedSpace Γ
  rw [D.image_endEmbedding]
  set A := {p : W | ∃ a, D.IsOver Γ p a ∧ a.1 ∈ Ioi t}
  set T := ⋃ i, ⋃ g : G, (fun v => Γ.leg i (inducedClass (L i).char g v)) '' U i
  have hA : IsOpen A := by
    show IsOpen {p : W | ∃ a, D.IsOver Γ p a ∧ a.1 ∈ Ioi t}
    rw [← D.image_endEmbedding]
    exact (D.isOpenEmbedding_endEmbedding Γ).isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  let Q := (⋃ g : G, (fun x => g • Γ.centre x) '' K₀) ∪
    ⋃ i, ⋃ g : G, (fun v => Γ.leg i (inducedClass (L i).char g v)) '' K₁ i
  have hQ : IsCompact Q :=
    (isCompact_iUnion fun g => hK₀.image
      ((continuous_const_smul g).comp Γ.isOpenEmbedding_centre.continuous)).union
    (isCompact_iUnion fun i => isCompact_iUnion fun g => (hK₁ i).image
      (Γ.isLocalDiffeomorph_leg i g).isLocalHomeomorph.continuous)
  refine hQ.of_isClosed_subset (hA.union (isOpen_tips Γ U hU)).isClosed_compl fun p hp => ?_
  rw [mem_compl_iff, mem_union, not_or] at hp
  obtain ⟨hpA, hpT⟩ := hp
  rcases Γ.exists_eq p with ⟨x, rfl⟩ | ⟨i, q, rfl⟩
  · rcases hC x with hx | ⟨hx, hxt⟩ | ⟨i, g, v, hr, rfl, hv | hv⟩
    · exact Or.inl (mem_iUnion.2 ⟨1, x, hx, one_smul G _⟩)
    · exact absurd ⟨_, Or.inl ⟨x, hx, rfl, rfl⟩, hxt⟩ hpA
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨g, v, hv,
        (Γ.leg_eq_centre_iff i g v _).2 ⟨hr, rfl⟩⟩⟩)
    · exact False.elim (hpT (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨g, v, hv,
        (Γ.leg_eq_centre_iff i g v _).2 ⟨hr, rfl⟩⟩⟩))
  · obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq q
    rcases hL i v with hv | hv | ⟨hv, hvt⟩ | ⟨hr, hv⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨g, v, hv, rfl⟩⟩)
    · exact False.elim (hpT (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨g, v, hv, rfl⟩⟩))
    · exact absurd ⟨_, Or.inr ⟨i, g, v, hv, rfl, rfl⟩, hvt⟩ hpA
    · refine Or.inl (mem_iUnion.2 ⟨g, _, hv, ?_⟩)
      show g • Γ.centre (K.arm i v) = _
      rw [← Γ.centre_smul]
      exact ((Γ.leg_eq_centre_iff i g v _).2 ⟨hr, rfl⟩).symm

/-- **The section is compact** if the rest below height zero is and avoids the tips. -/
theorem compactSpace_section (U : ∀ i, Set (L i).Plane)
    (hUleg : ∀ i, ∀ v ∈ U i, (v : EuclideanSpace ℝ (Fin 4)) ∉ D.legSet i)
    (h : IsCompact (D.endEmbedding Γ '' (univ ×ˢ Ioi 0) ∪
      ⋃ i, ⋃ g : G, (fun v => Γ.leg i (inducedClass (L i).char g v)) '' U i)ᶜ) :
    CompactSpace (D.Section Γ) := by
  letI := D.sectionChartedSpace Γ
  let f : D.Section Γ → W := fun y => ((y : D.endSet Γ) : W)
  have hf : IsInducing f :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing
  have hrange : range f = {p | ∃ a, D.IsOver Γ p a ∧ a.1 = 0} := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, D.isOver_section Γ y, rfl⟩
    · rintro ⟨a, ha, ha0⟩
      exact ⟨⟨⟨p, a, ha⟩, fun _ => (congrArg Prod.fst (value_eq ha)).trans ha0⟩, rfl⟩
  refine isCompact_univ_iff.1 (hf.isCompact_iff.2 ?_)
  rw [image_univ, hrange]
  refine h.of_isClosed_subset ?_ ?_
  · have hs : {p | ∃ a, D.IsOver Γ p a ∧ a.1 = 0} = {p | ∃ a, D.IsOver Γ p a ∧ (0 : ℝ) ≤ a.1} ∩
        (D.endEmbedding Γ '' (univ ×ˢ Ioi 0))ᶜ := by
      rw [D.image_endEmbedding]
      ext p
      constructor
      · rintro ⟨a, ha, ha0⟩
        refine ⟨⟨a, ha, ha0.ge⟩, fun ⟨a', ha', hpos⟩ => ?_⟩
        rw [mem_Ioi, ← ha.unique ha', ha0] at hpos
        exact lt_irrefl 0 hpos
      · rintro ⟨⟨a, ha, ha0⟩, hn⟩
        exact ⟨a, ha, le_antisymm (not_lt.1 fun h => hn ⟨a, ha, h⟩) ha0⟩
    rw [hs]
    exact (D.isClosed_tail Γ 0).inter
      ((D.isOpenEmbedding_endEmbedding Γ).isOpenMap _ (isOpen_univ.prod isOpen_Ioi)).isClosed_compl
  · rintro p ⟨a, ha, ha0⟩ (hp | hp)
    · rw [D.image_endEmbedding] at hp
      obtain ⟨a', ha', hpos⟩ := hp
      rw [mem_Ioi, ← ha.unique ha', ha0] at hpos
      exact lt_irrefl 0 hpos
    · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
      obtain ⟨g, v, hv, rfl⟩ := mem_iUnion.1 hp
      exact hUleg i v hv (exists_legValue_of_isOver ha).1

/-- A path with the values of a loop gives the monodromy of the section along the loop. -/
theorem sectionProj_monodromy [Finite G] [T2Space W] [ContinuousConstSMul G W]
    [T2Space B] [CompactSpace (D.Section Γ)] {γ : C(unitInterval, B)}
    {t₀ : ℝ} {P : C(unitInterval, W)} {c : G}
    (hP : ∀ u, ∃ line, D.IsOver Γ (P u) (t₀, γ u, line)) (hend : P 1 = c • P 0)
    (u : C(unitInterval, D.Section Γ)) (hu : ∀ r, D.sectionProj Γ (u r) = γ r) :
    u 1 = c • u 0 := by
  letI := D.sectionChartedSpace Γ
  have hq := D.isQuotientCoveringMap_sectionProj Γ
  let P₀ : C(unitInterval, D.endSet Γ) :=
    ⟨fun r => ⟨P r, (hP r).elim fun _ h => ⟨_, h⟩⟩, P.continuous.subtype_mk _⟩
  let Q : C(unitInterval, D.Section Γ) :=
    ⟨fun r => ((D.heightShift Γ).diffeomorph.symm (P₀ r)).1,
      continuous_fst.comp ((D.heightShift Γ).diffeomorph.symm.continuous.comp P₀.continuous)⟩
  have hQ : ∀ r, D.sectionProj Γ (Q r) = γ r ∧
      D.endEmbedding Γ (Q r, t₀) = P r := fun r => by
    obtain ⟨line, hl⟩ := hP r
    obtain ⟨⟨y, s⟩, hys⟩ := (D.heightShift Γ).diffeomorph.surjective (P₀ r)
    have hyp : D.endEmbedding Γ (y, s) = P r := congrArg Subtype.val hys
    have h2 := (hyp ▸ D.isOver_endEmbedding Γ (y, s)).unique hl
    have hQy : Q r = y := by
      show ((D.heightShift Γ).diffeomorph.symm (P₀ r)).1 = y
      rw [← hys]
      simp
    obtain rfl : s = t₀ := congrArg Prod.fst h2
    rw [hQy]
    exact ⟨congrArg (fun a : ℝ × B × (ℝ → W) => a.2.1) h2, hyp⟩
  have hQend : Q 1 = c • Q 0 := by
    have h := (D.isOpenEmbedding_endEmbedding Γ).injective
      (((hQ 1).2.trans hend).trans ((congrArg (c • ·) (hQ 0).2.symm).trans
        (D.endEmbedding_smul Γ c _ _).symm))
    exact congrArg Prod.fst h
  obtain ⟨a, ha⟩ := hq.apply_eq_iff_mem_orbit.1 ((hu 0).trans (hQ 0).1.symm)
  have := hq.toContinuousConstSMul
  have hlift : (u : unitInterval → D.Section Γ) = fun r => a • Q r :=
    hq.isCoveringMap.eq_of_comp_eq u.continuous ((continuous_const_smul a).comp Q.continuous)
      (funext fun r => (hu r).trans ((hQ r).1.symm.trans (hq.map_smul a).symm)) 0 ha.symm
  rw [congrFun hlift 1, congrFun hlift 0, hQend, smul_smul, smul_smul, mul_comm a c]

end EndMaps

end CassonGordon

end
