/-
Maps of the disc made of two maps of the disc that meet at one point.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding
import Mathlib.Topology.Homotopy.Basic

/-!
# Splicing along a pinched disc

A disc pinched along a chord becomes two discs with one common boundary point.  This gives the
juxtaposition of disks, the splice of a disk at a vertex of a polygon and that of two polygons
at a common vertex: on each of the two parts the spliced map is one of the two maps, read
through a map of the disc that is the node on the other part.  Boundary conditions are given by
the set in which each point of the circle may go, so that classes with any number of vertices
are treated at once.

## Main results

* `FloerAnalysis.Pinch.splice`: the spliced map.
* `FloerAnalysis.Pinch.boundaryIn_splice`: its boundary condition.
* `FloerAnalysis.Pinch.homotopicWith_splice`, `FloerAnalysis.Pinch.homotopicWith_splice_family`:
  its class depends neither on the representatives nor on the pinch within a continuous family.
* `FloerAnalysis.Pinch.hasDiscWinding_splice`: windings about a divisor add.
-/

noncomputable section

namespace FloerAnalysis

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- The map `u` sends every point `z` of the unit circle into the set `B z`. -/
def BoundaryIn (B : closedBall (0 : ℂ) 1 → Set X) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z ∈ B z

/-- The map `p` of the disc is joined to the identity by maps that keep the circle in itself. -/
def IsCircleDeformation (p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) : Prop :=
  ∃ F : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
    (∀ z, F (0, z) = z) ∧ (∀ z, F (1, z) = p z) ∧
      ∀ s, ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ‖(F (s, z) : ℂ)‖ = 1

/-- A map joined to the identity through maps of the circle keeps the circle in itself. -/
theorem IsCircleDeformation.norm_eq {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : IsCircleDeformation p) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    ‖(p z : ℂ)‖ = 1 := by
  obtain ⟨F, -, h1, hn⟩ := hp
  rw [← h1 z]
  exact hn 1 z hz

/-- A map of the disc into itself, extended to the plane by the identity. -/
def discSelfExtension (p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) (z : ℂ) : ℂ :=
  open Classical in
  if h : z ∈ closedBall (0 : ℂ) 1 then (p ⟨z, h⟩ : ℂ) else z

/-- Composing with a map joined to the identity keeps the number of turns. -/
theorem hasWinding_comp_deformation {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) {n : ℤ}
    (hn : HasWinding g n) {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : IsCircleDeformation p) : HasWinding (fun z => g (discSelfExtension p z)) n := by
  classical
  obtain ⟨F, h0, h1, hF⟩ := hp
  set Φ : ℝ → ℂ → ℂ := fun s z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then (F (projIcc 0 1 zero_le_one s, ⟨z, h⟩) : ℂ) else z
    with hΦ
  have hsph : ∀ (s : ℝ) (z : ℂ), ‖z‖ = 1 → Φ s z ∈ sphere (0 : ℂ) 1 := fun s z hz => by
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [mem_sphere_zero_iff_norm]
    simp only [hΦ, dif_pos hzb]
    exact hF _ _ hz
  have hΦc : ContinuousOn (fun a : ℝ × ℂ => Φ a.1 a.2) (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict (fun a => Φ a.1 a.2) =
        fun a => (F (projIcc 0 1 zero_le_one a.1.1, ⟨a.1.2, a.2.2⟩) : ℂ) := funext fun a => by
      simp only [hΦ, Set.domRestrict_apply, dif_pos a.2.2]
    rw [h]
    exact continuous_subtype_val.comp (F.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)))
  have key := MultiplicityUnique.hasWinding_of_homotopy (F := fun s z => g (Φ s z))
    (hg.comp (hΦc.mono (prod_mono_right sphere_subset_closedBall))
      fun a ha => hsph a.1 a.2 (mem_sphere_zero_iff_norm.1 ha.2))
    (fun s _ z hz => hn.ne_zero (mem_sphere_zero_iff_norm.1 (hsph s z hz)))
    (hn.congr fun z hz => by
      have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      simp only [hΦ, dif_pos hzb, projIcc_left]
      exact congrArg g (congrArg Subtype.val (h0 ⟨z, hzb⟩)).symm)
  refine key.congr fun z hz => ?_
  have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  simp only [hΦ, dif_pos hzb, projIcc_right, discSelfExtension]
  exact congrArg g (congrArg Subtype.val (h1 ⟨z, hzb⟩))

/-- A pinch of the closed disc: two closed parts that cover it, and for each part a map of the
disc that is constant, at a node on the circle, on the other part. -/
structure Pinch where
  /-- The part of the first map. -/
  lower : Set (closedBall (0 : ℂ) 1)
  /-- The part of the second map. -/
  upper : Set (closedBall (0 : ℂ) 1)
  /-- The first part is closed. -/
  isClosed_lower : IsClosed lower
  /-- The second part is closed. -/
  isClosed_upper : IsClosed upper
  /-- The parts cover the disc. -/
  cover : lower ∪ upper = univ
  /-- The map of the first part. -/
  fst : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)
  /-- The map of the second part. -/
  snd : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)
  /-- The node on the first disc. -/
  node₁ : closedBall (0 : ℂ) 1
  /-- The node on the second disc. -/
  node₂ : closedBall (0 : ℂ) 1
  /-- The first map is the node on the second part. -/
  fst_eq : ∀ z ∈ upper, fst z = node₁
  /-- The second map is the node on the first part. -/
  snd_eq : ∀ z ∈ lower, snd z = node₂
  /-- The first map is joined to the identity. -/
  fst_deformation : IsCircleDeformation fst
  /-- The second map is joined to the identity. -/
  snd_deformation : IsCircleDeformation snd
  /-- The node of the first disc is on the circle. -/
  norm_node₁ : ‖(node₁ : ℂ)‖ = 1
  /-- The node of the second disc is on the circle. -/
  norm_node₂ : ‖(node₂ : ℂ)‖ = 1

namespace Pinch

variable (P : Pinch)

/-- Every point is in one of the two parts. -/
theorem mem_upper_of_notMem {z : closedBall (0 : ℂ) 1} (hz : z ∉ P.lower) : z ∈ P.upper :=
  ((P.cover.symm ▸ mem_univ z : z ∈ P.lower ∪ P.upper)).resolve_left hz

open Classical in
/-- The spliced map: `u₁` through the first map on the first part, `u₂` through the second map
on the second part. -/
def splice (u₁ u₂ : C(closedBall (0 : ℂ) 1, X)) (h : u₁ P.node₁ = u₂ P.node₂) :
    C(closedBall (0 : ℂ) 1, X) where
  toFun z := if z ∈ P.lower then u₁ (P.fst z) else u₂ (P.snd z)
  continuous_toFun := by
    rw [← continuousOn_univ, ← P.cover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ P.isClosed_lower P.isClosed_upper
    · exact ((u₁.continuous.comp P.fst.continuous).continuousOn).congr fun z hz => if_pos hz
    · refine ((u₂.continuous.comp P.snd.continuous).continuousOn).congr fun z hz => ?_
      by_cases h' : z ∈ P.lower
      · rw [if_pos h', Function.comp_apply, P.fst_eq z hz, P.snd_eq z h', h]
      · exact if_neg h'

variable {P}
variable {u₁ u₂ v₁ v₂ : C(closedBall (0 : ℂ) 1, X)} {h : u₁ P.node₁ = u₂ P.node₂}

/-- On the first part the spliced map is the first map. -/
theorem splice_of_mem_lower {z : closedBall (0 : ℂ) 1} (hz : z ∈ P.lower) :
    P.splice u₁ u₂ h z = u₁ (P.fst z) :=
  if_pos hz

/-- On the second part the spliced map is the second map. -/
theorem splice_of_mem_upper {z : closedBall (0 : ℂ) 1} (hz : z ∈ P.upper) :
    P.splice u₁ u₂ h z = u₂ (P.snd z) := by
  by_cases h' : z ∈ P.lower
  · rw [splice_of_mem_lower h', P.fst_eq z hz, P.snd_eq z h', h]
  · exact if_neg h'

variable {B B₁ B₂ : closedBall (0 : ℂ) 1 → Set X}

/-- The spliced map has the boundary condition carried over from the two parts. -/
theorem boundaryIn_splice (h₁ : BoundaryIn B₁ u₁) (h₂ : BoundaryIn B₂ u₂)
    (hlow : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → z ∈ P.lower → B₁ (P.fst z) ⊆ B z)
    (hup : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → z ∈ P.upper → B₂ (P.snd z) ⊆ B z) :
    BoundaryIn B (P.splice u₁ u₂ h) := by
  intro z hz
  by_cases h' : z ∈ P.lower
  · rw [splice_of_mem_lower h']
    exact hlow z hz h' (h₁ _ (P.fst_deformation.norm_eq hz))
  · rw [splice_of_mem_upper (P.mem_upper_of_notMem h')]
    exact hup z hz (P.mem_upper_of_notMem h') (h₂ _ (P.snd_deformation.norm_eq hz))

/-- Homotopic pieces give homotopic spliced maps, when the node is fixed. -/
theorem homotopicWith_splice (hu₁ : ContinuousMap.HomotopicWith u₁ v₁ (BoundaryIn B₁))
    (hu₂ : ContinuousMap.HomotopicWith u₂ v₂ (BoundaryIn B₂)) {m : X}
    (hm₁ : B₁ P.node₁ ⊆ {m}) (hm₂ : B₂ P.node₂ ⊆ {m})
    (h : u₁ P.node₁ = u₂ P.node₂) (h' : v₁ P.node₁ = v₂ P.node₂)
    (hlow : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → z ∈ P.lower → B₁ (P.fst z) ⊆ B z)
    (hup : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → z ∈ P.upper → B₂ (P.snd z) ⊆ B z) :
    ContinuousMap.HomotopicWith (P.splice u₁ u₂ h) (P.splice v₁ v₂ h') (BoundaryIn B) := by
  classical
  obtain ⟨H₁⟩ := hu₁
  obtain ⟨H₂⟩ := hu₂
  have hnode : ∀ s, H₁ (s, P.node₁) = H₂ (s, P.node₂) := fun s => by
    have e1 : H₁ (s, P.node₁) ∈ B₁ P.node₁ := H₁.prop s P.node₁ P.norm_node₁
    have e2 : H₂ (s, P.node₂) ∈ B₂ P.node₂ := H₂.prop s P.node₂ P.norm_node₂
    rw [mem_singleton_iff.1 (hm₁ e1), mem_singleton_iff.1 (hm₂ e2)]
  refine ⟨{ toFun := fun a => if a.2 ∈ P.lower then H₁ (a.1, P.fst a.2) else H₂ (a.1, P.snd a.2)
            continuous_toFun := ?_
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_
            prop' := fun s => ?_ }⟩
  · have hA : IsClosed {a : I × closedBall (0 : ℂ) 1 | a.2 ∈ P.lower} :=
      P.isClosed_lower.preimage continuous_snd
    have hB : IsClosed {a : I × closedBall (0 : ℂ) 1 | a.2 ∈ P.upper} :=
      P.isClosed_upper.preimage continuous_snd
    have hAB : {a : I × closedBall (0 : ℂ) 1 | a.2 ∈ P.lower} ∪ {a | a.2 ∈ P.upper} = univ :=
      eq_univ_of_forall fun a => (P.cover.symm ▸ mem_univ a.2 : a.2 ∈ P.lower ∪ P.upper)
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact ((H₁.continuous.comp (continuous_fst.prodMk
        (P.fst.continuous.comp continuous_snd))).continuousOn).congr fun a ha => if_pos ha
    · refine ((H₂.continuous.comp (continuous_fst.prodMk
        (P.snd.continuous.comp continuous_snd))).continuousOn).congr fun a ha => ?_
      by_cases h' : a.2 ∈ P.lower
      · rw [if_pos h']
        change H₁ (a.1, P.fst a.2) = H₂ (a.1, P.snd a.2)
        rw [P.fst_eq _ ha, P.snd_eq _ h']
        exact hnode a.1
      · exact if_neg h'
  · by_cases h'' : z ∈ P.lower
    · simp only [if_pos h'', splice_of_mem_lower h'']
      exact H₁.apply_zero _
    · simp only [if_neg h'', splice_of_mem_upper (P.mem_upper_of_notMem h'')]
      exact H₂.apply_zero _
  · by_cases h'' : z ∈ P.lower
    · simp only [if_pos h'', splice_of_mem_lower h'']
      exact H₁.apply_one _
    · simp only [if_neg h'', splice_of_mem_upper (P.mem_upper_of_notMem h'')]
      exact H₂.apply_one _
  · intro z hz
    change (if z ∈ P.lower then H₁ (s, P.fst z) else H₂ (s, P.snd z)) ∈ B z
    split_ifs with h''
    · exact hlow z hz h'' (H₁.prop s (P.fst z) (P.fst_deformation.norm_eq hz))
    · exact hup z hz (P.mem_upper_of_notMem h'')
        (H₂.prop s (P.snd z) (P.snd_deformation.norm_eq hz))

/-- A continuous family of pinches with fixed nodes gives homotopic spliced maps. -/
theorem homotopicWith_splice_family (Q : I → Pinch)
    (hfst : Continuous fun a : I × closedBall (0 : ℂ) 1 => (Q a.1).fst a.2)
    (hsnd : Continuous fun a : I × closedBall (0 : ℂ) 1 => (Q a.1).snd a.2)
    (hlc : IsClosed {a : I × closedBall (0 : ℂ) 1 | a.2 ∈ (Q a.1).lower})
    (huc : IsClosed {a : I × closedBall (0 : ℂ) 1 | a.2 ∈ (Q a.1).upper})
    (hn₁ : ∀ s, (Q s).node₁ = (Q 0).node₁) (hn₂ : ∀ s, (Q s).node₂ = (Q 0).node₂)
    (h₁ : BoundaryIn B₁ u₁) (h₂ : BoundaryIn B₂ u₂)
    (hlow : ∀ s, ∀ z : closedBall (0 : ℂ) 1,
      ‖(z : ℂ)‖ = 1 → z ∈ (Q s).lower → B₁ ((Q s).fst z) ⊆ B z)
    (hup : ∀ s, ∀ z : closedBall (0 : ℂ) 1,
      ‖(z : ℂ)‖ = 1 → z ∈ (Q s).upper → B₂ ((Q s).snd z) ⊆ B z)
    (h : u₁ (Q 0).node₁ = u₂ (Q 0).node₂) (h' : u₁ (Q 1).node₁ = u₂ (Q 1).node₂) :
    ContinuousMap.HomotopicWith ((Q 0).splice u₁ u₂ h) ((Q 1).splice u₁ u₂ h') (BoundaryIn B) := by
  classical
  have hs : ∀ s, u₁ (Q s).node₁ = u₂ (Q s).node₂ := fun s => by rw [hn₁, hn₂, h]
  refine ⟨{ toFun := fun a => (Q a.1).splice u₁ u₂ (hs a.1) a.2
            continuous_toFun := ?_
            map_zero_left := fun z => rfl
            map_one_left := fun z => rfl
            prop' := fun s => boundaryIn_splice (h := hs s) h₁ h₂ (hlow s) (hup s) }⟩
  have hAB : {a : I × closedBall (0 : ℂ) 1 | a.2 ∈ (Q a.1).lower} ∪
      {a | a.2 ∈ (Q a.1).upper} = univ :=
    eq_univ_of_forall fun a =>
      ((Q a.1).cover.symm ▸ mem_univ a.2 : a.2 ∈ (Q a.1).lower ∪ (Q a.1).upper)
  rw [← continuousOn_univ, ← hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hlc huc
  · exact ((u₁.continuous.comp hfst).continuousOn).congr fun a ha => splice_of_mem_lower ha
  · exact ((u₂.continuous.comp hsnd).continuousOn).congr fun a ha => splice_of_mem_upper ha

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {q : (Fin d → S) → X}
  {w : S} {n m : ℤ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The extension of a map of the disc to the plane has the values of the map on the disc. -/
theorem diskExtension_coe (u : C(closedBall (0 : ℂ) 1, X)) (z : closedBall (0 : ℂ) 1) :
    diskExtension u z = u z := by
  simp only [diskExtension, dif_pos z.2]

/-- The windings of the two pieces about a divisor add up to that of the spliced map. -/
theorem hasDiscWinding_splice (hq : Function.Surjective q)
    (h : u₁ P.node₁ = u₂ P.node₂) (hn : HasDiscWinding q w (diskExtension u₁) n)
    (hm : HasDiscWinding q w (diskExtension u₂) m) :
    HasDiscWinding q w (diskExtension (P.splice u₁ u₂ h)) (n + m) := by
  classical
  obtain ⟨G₁, hG₁, hl₁, hw₁⟩ := hn
  obtain ⟨G₂, hG₂, hl₂, hw₂⟩ := hm
  obtain ⟨p, hp⟩ := hq (u₁ P.node₁)
  obtain ⟨α, hα, hαe⟩ := hl₁ _ P.node₁.2 p (by rw [diskExtension_coe, hp])
  obtain ⟨β, hβ, hβe⟩ := hl₂ _ P.node₂.2 p (by rw [diskExtension_coe, hp, h])
  have hnode : (α / β) • G₂ P.node₂ = G₁ P.node₁ := by
    rw [hβe, hαe, smul_smul, div_mul_cancel₀ α hβ]
  set G : ℂ → Fin (d + 1) → ℂ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then
    (if ⟨z, hz⟩ ∈ P.lower then G₁ (P.fst ⟨z, hz⟩) else (α / β) • G₂ (P.snd ⟨z, hz⟩)) else 0
    with hG
  have hup : ∀ (z : closedBall (0 : ℂ) 1), z ∈ P.upper → G z = (α / β) • G₂ (P.snd z) :=
    fun z hz => by
      simp only [hG, dif_pos z.2, Subtype.coe_eta]
      split_ifs with h'
      · rw [P.fst_eq z hz, P.snd_eq z h', hnode]
      · rfl
  refine ⟨G, ?_, fun z hz r hr => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ, ← P.cover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ P.isClosed_lower P.isClosed_upper
    · refine ((hG₁.comp_continuous (continuous_subtype_val.comp P.fst.continuous)
        fun x => (P.fst x).2).continuousOn).congr fun z hz => ?_
      simp only [Set.domRestrict_apply, hG, dif_pos z.2, Subtype.coe_eta, if_pos hz,
        Function.comp_apply]
    · refine (((hG₂.comp_continuous (continuous_subtype_val.comp P.snd.continuous)
        fun x => (P.snd x).2).const_smul (α / β)).continuousOn).congr fun z hz => ?_
      simp only [Set.domRestrict_apply, hup z hz, Pi.smul_apply, Function.comp_apply]
  · rw [diskExtension_coe _ ⟨z, hz⟩] at hr
    by_cases h' : (⟨z, hz⟩ : closedBall (0 : ℂ) 1) ∈ P.lower
    · rw [splice_of_mem_lower h', ← diskExtension_coe u₁] at hr
      simp only [hG, dif_pos hz, if_pos h']
      exact hl₁ _ (P.fst ⟨z, hz⟩).2 r hr
    · rw [splice_of_mem_upper (P.mem_upper_of_notMem h'), ← diskExtension_coe u₂] at hr
      obtain ⟨c, hc, hce⟩ := hl₂ _ (P.snd ⟨z, hz⟩).2 r hr
      refine ⟨α / β * c, mul_ne_zero (div_ne_zero hα hβ) hc, ?_⟩
      simp only [hG, dif_pos hz, if_neg h', hce, smul_smul]
  · have hc₁ : ContinuousOn (fun z => G₁ z 0) (sphere 0 1) :=
      ((continuous_apply 0).comp_continuousOn hG₁).mono sphere_subset_closedBall
    have hc₂ : ContinuousOn (fun z => G₂ z 0) (sphere 0 1) :=
      ((continuous_apply 0).comp_continuousOn hG₂).mono sphere_subset_closedBall
    have hg0 : G₁ P.node₁ 0 ≠ 0 := hw₁.ne_zero P.norm_node₁
    have hA := hasWinding_comp_deformation hc₁ hw₁ P.fst_deformation
    have hB := (hasWinding_const (div_ne_zero hα hβ)).mul
      (hasWinding_comp_deformation hc₂ hw₂ P.snd_deformation)
    have hAB := (hasWinding_const (inv_ne_zero hg0)).mul (hA.mul hB)
    simp only [zero_add] at hAB
    refine hAB.congr fun z hz => ?_
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    have h0 : α / β * G₂ P.node₂ 0 = G₁ P.node₁ 0 := congrFun hnode 0
    simp only [hG, discSelfExtension, dif_pos hzb]
    split_ifs with h'
    · rw [P.snd_eq _ h', h0]
      field_simp
    · rw [P.fst_eq _ (P.mem_upper_of_notMem h')]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp

end Pinch

end FloerAnalysis
