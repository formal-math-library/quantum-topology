/-
Normal forms given by frames.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Fill
import Canon.Lemmas.DefectTQFT.Gray.Grid.Collapse

/-!
# Normal forms given by frames

A picture on a box of space, the marks of which only see the nearest point of a core box inside,
is carried to the unit cube by a frame: a triangular map that carries the faces of the cube to
planes outside the core. A morphism is a framed normal form when it is in normal form in a
picture pulled back along a frame. All frames differ by triangular maps of the cube, so framed
normal forms with the same picture and places in space, and the same sphere around, are equal;
a triangular map of space carries one to another.

## Main definitions and results

* `DefectTQFT.boxClamp`, `DefectTQFT.IsCellFrame`, `DefectTQFT.IsCellFrame.exists_map`.
* `DefectTQFT.IsFrameNormal`, `DefectTQFT.IsFramedNormal`, `DefectTQFT.IsFramedNormal.unique`,
  `DefectTQFT.IsFramedNormal.transport`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- The nearest point of the box from `lo` to `hi`. -/
def boxClamp (lo hi r : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => max (lo i) (min (hi i) (r i))

/-- A triangular map carrying each face of the unit cube to a plane outside the core box from `lo`
to `hi`, on the side of the face. -/
structure IsCellFrame (F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (lo hi : Fin 3 → ℝ) : Prop
    extends IsTriangular F where
  apply_zero : ∀ q i, q i = 0 → F q i = F 0 i
  apply_one : ∀ q i, q i = 1 → F q i = F 1 i
  zero_lt : ∀ i, F 0 i < lo i
  lt_one : ∀ i, hi i < F 1 i
  lo_lt : ∀ i, lo i < hi i

namespace IsTriangular

variable {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}

/-- Lines along the first axis go to such lines. -/
theorem apply_eq_of_line (h : IsTriangular T) {q q' : Fin 3 → ℝ}
    (e : ∀ j, j ≠ 0 → q' j = q j) (j : Fin 3) (hj : j ≠ 0) : T q' j = T q j :=
  h.apply_eq j q' q fun l hl => e l fun h0 => hj (le_antisymm (h0 ▸ hl) (Fin.zero_le _))

end IsTriangular

/-- Boxes around a core box differ by an axis map that fixes the core and keeps nearest points. -/
theorem exists_squeeze {lo hi L L' U U' : Fin 3 → ℝ} (h : ∀ i, lo i < hi i) (hL : ∀ i, L i < lo i)
    (hL' : ∀ i, L' i < lo i) (hU : ∀ i, hi i < U i) (hU' : ∀ i, hi i < U' i) :
    ∃ E : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox E ∧
      (∀ r i, r i = L i → E r i = L' i) ∧ (∀ r i, r i = U i → E r i = U' i) ∧
      (∀ r, boxClamp lo hi (E r) = boxClamp lo hi r) ∧ (∀ r ∈ Icc lo hi, E r = r) ∧
      ∀ r, E r ∈ Icc lo hi → r ∈ Icc lo hi := by
  classical
  set A := fun i => min (L i) (L' i) - 1 with hA
  set Z := fun i => max (U i) (U' i) + 1 with hZ
  let nd := fun (m v : Fin 3 → ℝ) (i : Fin 3) => marginNodes (A i) (m i) (lo i) (hi i) (v i) (Z i)
  have hnd : ∀ m v : Fin 3 → ℝ, (∀ i, A i < m i ∧ m i < lo i) → (∀ i, hi i < v i ∧ v i < Z i) →
      ∀ i, ∀ j < 5, nd m v i j < nd m v i (j + 1) := by
    intro m v hm hv i j hj
    interval_cases j <;> simp only [nd, marginNodes]
    exacts [(hm i).1, (hm i).2, h i, (hv i).1, (hv i).2]
  have hn := hnd L U (fun i => ⟨by linarith [min_le_left (L i) (L' i)], hL i⟩)
    fun i => ⟨hU i, by linarith [le_max_left (U i) (U' i)]⟩
  have hn' := hnd L' U' (fun i => ⟨by linarith [min_le_right (L i) (L' i)], hL' i⟩)
    fun i => ⟨hU' i, by linarith [le_max_right (U i) (U' i)]⟩
  set g := fun i => nodeMap 5 (nd L U i) (nd L' U' i) with hg
  have hm : ∀ i, StrictMono (g i) := fun i => strictMono_nodeMap (hn i) (hn' i)
  have hnode : ∀ i, ∀ j ≤ 5, g i (nd L U i j) = nd L' U' i j := fun i j hj =>
    nodeMap_node (c' := nd L' U' i) (hn i) rfl rfl hj
  have hcore : ∀ i x, lo i ≤ x → x ≤ hi i → g i x = x := fun i x h1 h2 => by
    show nodeMap 5 _ _ x = x
    rw [nodeMap_segment (c' := nd L' U' i) (hn i) rfl (i := 2) (by norm_num) h1 h2]
    simp only [nd, marginNodes]
    rw [div_self (sub_pos.2 (h i)).ne']
    ring
  have hsurj : ∀ i, Function.Surjective (g i) := fun i => fun y =>
    ⟨nodeMap 5 (nd L' U' i) (nd L U i) y,
      nodeMap_nodeMap (c' := nd L U i) (hn' i) (hn i) rfl rfl y⟩
  obtain ⟨E, E1, E2, hE⟩ := exists_axisMap (g := g)
    (fun i => isPiecewiseAffine_nodeMap _ _ _) hm hsurj
  have hmem : ∀ r i, (lo i ≤ E r i ↔ lo i ≤ r i) ∧ (E r i ≤ hi i ↔ r i ≤ hi i) := fun r i => by
    rw [hE]
    constructor
    · conv_lhs => rw [← hcore i (lo i) le_rfl (h i).le]
      exact (hm i).le_iff_le
    · conv_lhs => rw [← hcore i (hi i) (h i).le le_rfl]
      exact (hm i).le_iff_le
  refine ⟨E, ⟨E1, E2, g, hm, hE⟩, fun r i e => ?_, fun r i e => ?_, fun r => ?_, fun r hr => ?_,
    fun r hr => ⟨fun i => (hmem r i).1.1 (hr.1 i), fun i => (hmem r i).2.1 (hr.2 i)⟩⟩
  · rw [hE, e]
    exact hnode i 1 (by norm_num)
  · rw [hE, e]
    exact hnode i 4 (by norm_num)
  · funext i
    simp only [boxClamp]
    obtain ⟨m₁, m₂⟩ := hmem r i
    rcases lt_or_ge (r i) (lo i) with h1 | h1
    · have := not_le.1 (mt m₁.1 (not_le.2 h1))
      rw [max_eq_left ((min_le_right _ _).trans this.le),
        max_eq_left ((min_le_right _ _).trans h1.le)]
    rcases lt_or_ge (hi i) (r i) with h2 | h2
    · have := not_le.1 (mt m₂.1 (not_le.2 h2))
      rw [min_eq_left this.le, min_eq_left h2.le]
    · rw [hE, hcore i _ h1 h2]
  · funext i
    rw [hE]
    exact hcore i _ (hr.1 i) (hr.2 i)

namespace IsCellFrame

variable {F F' : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ}

/-- The side of a face is seen in space. -/
theorem apply_le_zero_iff (h : IsCellFrame F lo hi) (q : Fin 3 → ℝ) (i : Fin 3) :
    F q i ≤ F 0 i ↔ q i ≤ 0 := by
  classical
  rw [← h.apply_zero (Function.update q i 0) i (Function.update_self ..)]
  simpa using h.le_iff i q (Function.update q i 0) fun j hj =>
    (Function.update_of_ne hj.ne' ..).symm

/-- The side of a face is seen in space. -/
theorem zero_apply_le_iff (h : IsCellFrame F lo hi) (q : Fin 3 → ℝ) (i : Fin 3) :
    F 0 i ≤ F q i ↔ 0 ≤ q i := by
  classical
  rw [← h.apply_zero (Function.update q i 0) i (Function.update_self ..)]
  simpa using h.le_iff i (Function.update q i 0) q fun j hj => Function.update_of_ne hj.ne' ..

/-- The side of a face is seen in space. -/
theorem apply_le_one_iff (h : IsCellFrame F lo hi) (q : Fin 3 → ℝ) (i : Fin 3) :
    F q i ≤ F 1 i ↔ q i ≤ 1 := by
  classical
  rw [← h.apply_one (Function.update q i 1) i (Function.update_self ..)]
  simpa using h.le_iff i q (Function.update q i 1) fun j hj =>
    (Function.update_of_ne hj.ne' ..).symm

/-- The side of a face is seen in space. -/
theorem one_apply_le_iff (h : IsCellFrame F lo hi) (q : Fin 3 → ℝ) (i : Fin 3) :
    F 1 i ≤ F q i ↔ 1 ≤ q i := by
  classical
  rw [← h.apply_one (Function.update q i 1) i (Function.update_self ..)]
  simpa using h.le_iff i (Function.update q i 1) q fun j hj => Function.update_of_ne hj.ne' ..

/-- The points over the core are inside the open cube. -/
theorem mem_Ioo (h : IsCellFrame F lo hi) {q : Fin 3 → ℝ} (hq : F q ∈ Icc lo hi) (i : Fin 3) :
    q i ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [← not_le, ← h.apply_le_zero_iff, not_le]
    exact (h.zero_lt i).trans_le (hq.1 i)
  · rw [← not_le, ← h.one_apply_le_iff, not_le]
    exact (hq.2 i).trans_lt (h.lt_one i)

/-- The points over the core keep a positive depth in the cube. -/
theorem exists_depth (h : IsCellFrame F lo hi) :
    ∃ ε > 0, ∀ q, F q ∈ Icc lo hi → ε ≤ cubeDepth q := by
  obtain ⟨q, hq, hmin⟩ := (F.isCompact_preimage.2 isCompact_Icc).exists_isMinOn
    ⟨F.symm lo, show F (F.symm lo) ∈ Icc lo hi by
      rw [F.apply_symm_apply]; exact ⟨le_rfl, fun i => (h.lo_lt i).le⟩⟩
    (f := cubeDepth) (by unfold cubeDepth endDist; fun_prop)
  refine ⟨cubeDepth q, ?_, fun r hr => hmin hr⟩
  have := fun i => h.mem_Ioo (q := q) hq i
  simp only [cubeDepth, endDist, lt_min_iff]
  exact ⟨⟨⟨(this 0).1, by linarith [(this 0).2]⟩, ⟨(this 1).1, by linarith [(this 1).2]⟩⟩,
    ⟨(this 2).1, by linarith [(this 2).2]⟩⟩

/-- A frame composed with an axis map that fixes the core is a frame. -/
theorem trans_axis (h : IsCellFrame F lo hi) {E : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hE : IsAxisBox E)
    {L U : Fin 3 → ℝ} (hL : ∀ r i, r i = F 0 i → E r i = L i)
    (hU : ∀ r i, r i = F 1 i → E r i = U i) (hL' : ∀ i, L i < lo i) (hU' : ∀ i, hi i < U i) :
    IsCellFrame (F.trans E) lo hi ∧ (F.trans E) 0 = L ∧ (F.trans E) 1 = U := by
  have e0 : (F.trans E) 0 = L := funext fun i => hL _ i rfl
  have e1 : (F.trans E) 1 = U := funext fun i => hU _ i rfl
  exact ⟨{ toIsTriangular := h.toIsTriangular.trans (.of_axisBox hE)
           apply_zero := fun q i hq => by rw [e0]; exact hL _ i (h.apply_zero q i hq)
           apply_one := fun q i hq => by rw [e1]; exact hU _ i (h.apply_one q i hq)
           zero_lt := fun i => by rw [e0]; exact hL' i
           lt_one := fun i => by rw [e1]; exact hU' i
           lo_lt := h.lo_lt }, e0, e1⟩

/-- A frame can put the faces onto any planes outside the core. -/
theorem exists_renormalise (h : IsCellFrame F lo hi) {L U : Fin 3 → ℝ} (hL : ∀ i, L i < lo i)
    (hU : ∀ i, hi i < U i) :
    ∃ F' : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F' lo hi ∧ F' 0 = L ∧ F' 1 = U ∧
      (∀ q, boxClamp lo hi (F' q) = boxClamp lo hi (F q)) ∧
      (∀ q, F q ∈ Icc lo hi → F' q = F q) ∧ ∀ q, F' q ∈ Icc lo hi → F q ∈ Icc lo hi := by
  obtain ⟨E, hE, e0, e1, ec, ef, ei⟩ := exists_squeeze h.lo_lt h.zero_lt hL h.lt_one hU
  obtain ⟨hF, h0, h1⟩ := h.trans_axis hE e0 e1 hL hU
  exact ⟨F.trans E, hF, h0, h1, fun q => ec _, fun q hq => ef _ hq, fun q hq => ei _ hq⟩

/-- Two frames around the same core differ by a triangular map of the cube that keeps the nearest
points of the core and is exact over it. -/
theorem exists_map (h : IsCellFrame F lo hi) (h' : IsCellFrame F' lo hi) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsTriangular T ∧ IsCubeMap T ∧ IsCubeMap T.symm ∧
      (∀ q, boxClamp lo hi (F' (T q)) = boxClamp lo hi (F q)) ∧
      (∀ q, F q ∈ Icc lo hi → F' (T q) = F q) ∧
      ∀ q, F' (T q) ∈ Icc lo hi → F q ∈ Icc lo hi := by
  obtain ⟨F₂, h₂, e0, e1, ec, ef, ei⟩ := h.exists_renormalise h'.zero_lt h'.lt_one
  have hT : ∀ q, F' ((F₂.trans F'.symm) q) = F₂ q := fun q => F'.apply_symm_apply _
  have cube : ∀ {A B : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}, IsCellFrame A lo hi → IsCellFrame B lo hi →
      B 0 = A 0 → B 1 = A 1 → IsCubeMap (A.trans B.symm) := fun {A B} hA hB a0 a1 => by
    have key : ∀ q i, ((A.trans B.symm) q i ≤ 0 ↔ q i ≤ 0) ∧
        (0 ≤ (A.trans B.symm) q i ↔ 0 ≤ q i) ∧ ((A.trans B.symm) q i ≤ 1 ↔ q i ≤ 1) ∧
        (1 ≤ (A.trans B.symm) q i ↔ 1 ≤ q i) := fun q i => by
      simp only [← hA.apply_le_zero_iff q i, ← hA.zero_apply_le_iff q i,
        ← hA.apply_le_one_iff q i, ← hA.one_apply_le_iff q i, ← a0, ← a1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [← hB.apply_le_zero_iff, ← hB.zero_apply_le_iff, ← hB.apply_le_one_iff,
          ← hB.one_apply_le_iff, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    exact ⟨fun q hq => ⟨fun i => (key q i).2.1.2 (hq.1 i), fun i => (key q i).2.2.1.2 (hq.2 i)⟩,
      fun q _ i e => le_antisymm ((key q i).1.2 e.le) ((key q i).2.1.2 e.ge),
      fun q _ i e => le_antisymm ((key q i).2.2.1.2 e.le) ((key q i).2.2.2.2 e.ge)⟩
  refine ⟨F₂.trans F'.symm, h₂.toIsTriangular.trans h'.toIsTriangular.symm,
    cube h₂ h' e0.symm e1.symm, ?_, fun q => by rw [hT, ec], fun q hq => by rw [hT, ef q hq],
    fun q hq => ei q (hT q ▸ hq)⟩
  exact cube h' h₂ e0 e1

end IsCellFrame

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- The morphism is in normal form in the picture `G` on the part `R` of space pulled back to the
cube along the frame `F` for the core from `lo` to `hi`, with the incoming end at `π` in space and
the sphere `ν` on the boundary. -/
structure IsFrameNormal (f : M ⟶ N) (ψ : N.complex.Space → Fin 3 → ℝ)
    (ν : (Fin 3 → ℝ) → Mark D.Label) (F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (lo hi : Fin 3 → ℝ)
    (G : (Fin 3 → ℝ) → Mark D.Label) (R : Set (Fin 3 → ℝ))
    (π : M.complex.Space → Fin 3 → ℝ) : Prop where
  frame : IsCellFrame F lo hi
  normal : ∃ δ, IsNormal f δ ψ {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} (fun q => G (F q))
    fun x => F.symm (π x)
  boundary : EqOn (fun q => G (F q)) ν cubeBoundary

/-- The morphism is in normal form in the picture `G` on the part `R` of space along some frame. -/
def IsFramedNormal (f : M ⟶ N) (ψ : N.complex.Space → Fin 3 → ℝ)
    (ν : (Fin 3 → ℝ) → Mark D.Label) (lo hi : Fin 3 → ℝ) (G : (Fin 3 → ℝ) → Mark D.Label)
    (R : Set (Fin 3 → ℝ)) (π : M.complex.Space → Fin 3 → ℝ) : Prop :=
  ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsFrameNormal f ψ ν F lo hi G R π

namespace IsFramedNormal

variable {f g : M ⟶ N} {ψ : N.complex.Space → Fin 3 → ℝ} {ν : (Fin 3 → ℝ) → Mark D.Label}
  {lo hi : Fin 3 → ℝ} {G G' : (Fin 3 → ℝ) → Mark D.Label} {R R' : Set (Fin 3 → ℝ)}
  {π : M.complex.Space → Fin 3 → ℝ}

/-- Framed normal forms with the same picture and places in space are equal. -/
theorem unique (hf : IsFramedNormal f ψ ν lo hi G R π) (hg : IsFramedNormal g ψ ν lo hi G R π)
    (hG : ∀ r, G (boxClamp lo hi r) = G r) (hR : ∀ r ∉ R, r ∈ Icc lo hi)
    (hπ : ∀ x, π x ∈ Icc lo hi) : f = g := by
  obtain ⟨F, hF, ⟨δ, hf⟩, eF⟩ := hf
  obtain ⟨F', hF', ⟨δ', hg⟩, eF'⟩ := hg
  obtain ⟨T, hT, hc, hc', hcl, hex, hin⟩ := hF.exists_map hF'
  have hmarks : ∀ q, G (F' (T q)) = G (F q) := fun q => by rw [← hG, hcl, hG]
  have hreg : ∀ q, F' (T q) ∈ R ↔ F q ∈ R := fun q => by
    by_cases h : F q ∈ Icc lo hi
    · rw [hex q h]
    · exact ⟨fun _ => by_contra fun h' => h (hR _ h'),
        fun _ => by_contra fun h' => h (hin q (hR _ h'))⟩
  refine hf.eq_of_map hg (hT.keepsMarks fun v _ => hmarks v) ?_ hc hc'
    (fun k q _ q' _ e => hT.apply_eq_of_line e) (fun p hp => ?_) fun x => ?_
  · ext p
    constructor
    · rintro ⟨q, ⟨hq, hqR⟩, rfl⟩
      have := hc.mapsTo ⟨fun i => (hq i).1, fun i => (hq i).2⟩
      exact ⟨fun i => ⟨this.1 i, this.2 i⟩, (hreg q).2 hqR⟩
    · rintro ⟨hp, hpR⟩
      have := hc'.mapsTo ⟨fun i => (hp i).1, fun i => (hp i).2⟩
      refine ⟨T.symm p, ⟨fun i => ⟨this.1 i, this.2 i⟩, ?_⟩, T.apply_symm_apply p⟩
      rwa [← hreg, T.apply_symm_apply]
  · have hb := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    exact congrArg Mark.stratum ((eF hb).trans (eF' hb).symm)
  · apply F'.injective
    rw [hex _ (by rw [F.apply_symm_apply]; exact hπ x), F.apply_symm_apply, F'.apply_symm_apply]

/-- A triangular map of space that carries the picture to another, faces to planes outside the
new core, carries framed normal forms along. -/
theorem transport (hf : IsFramedNormal f ψ ν lo hi G R π)
    {Ψ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hΨ : IsTriangular Ψ) {lo' hi' L U : Fin 3 → ℝ}
    (h' : ∀ i, lo' i < hi' i) (hL : ∀ i, L i < lo i) (hU : ∀ i, hi i < U i)
    (hΨL : ∀ r i, r i = L i → Ψ r i = Ψ L i) (hΨU : ∀ r i, r i = U i → Ψ r i = Ψ U i)
    (hL' : ∀ i, Ψ L i < lo' i) (hU' : ∀ i, hi' i < Ψ U i)
    (hG : ∀ r, G (boxClamp lo hi r) = G r) (hR : ∀ r ∉ R, r ∈ Icc lo hi)
    (hπ : ∀ x, π x ∈ Icc lo hi) (hGG : ∀ r, G' (Ψ r) = G r) (hRR : ∀ r, Ψ r ∈ R' ↔ r ∈ R) :
    IsFramedNormal f ψ ν lo' hi' G' R' fun x => Ψ (π x) := by
  obtain ⟨F, hF, ⟨δ, hN⟩, eF⟩ := hf
  obtain ⟨F₂, h₂, e0, e1, ec, ef, ei⟩ := hF.exists_renormalise hL hU
  have hmarks : ∀ q, G' (Ψ (F₂ q)) = G (F q) := fun q => by rw [hGG, ← hG, ec, hG]
  have hreg : ∀ q, Ψ (F₂ q) ∈ R' ↔ F q ∈ R := fun q => by
    rw [hRR]
    by_cases h : F q ∈ Icc lo hi
    · rw [ef q h]
    · exact ⟨fun _ => by_contra fun h' => h (hR _ h'),
        fun _ => by_contra fun h' => h (ei q (hR _ h'))⟩
  refine ⟨F₂.trans Ψ, ?_, ⟨δ, ?_⟩, fun q hq => (hmarks q).trans (eF hq)⟩
  · have e0' : (F₂.trans Ψ) 0 = Ψ L := congrArg Ψ e0
    have e1' : (F₂.trans Ψ) 1 = Ψ U := congrArg Ψ e1
    exact
      { toIsTriangular := h₂.toIsTriangular.trans hΨ
        apply_zero := fun q i hq => by
          rw [e0']; exact hΨL _ i ((h₂.apply_zero q i hq).trans (congrFun e0 i))
        apply_one := fun q i hq => by
          rw [e1']; exact hΨU _ i ((h₂.apply_one q i hq).trans (congrFun e1 i))
        zero_lt := fun i => by rw [e0']; exact hL' i
        lt_one := fun i => by rw [e1']; exact hU' i
        lo_lt := h' }
  · have eX : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ (F₂.trans Ψ) q ∈ R'} =
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} := Set.ext fun q => and_congr_right' (hreg q)
    have eρ : (fun x => (F₂.trans Ψ).symm (Ψ (π x))) = fun x => F.symm (π x) := funext fun x => by
      apply (F₂.trans Ψ).injective
      rw [Homeomorph.apply_symm_apply, Homeomorph.trans_apply,
        ef _ (by rw [F.apply_symm_apply]; exact hπ x), F.apply_symm_apply]
    rw [eX, eρ, show (fun q => G' ((F₂.trans Ψ) q)) = fun q => G (F q) from funext hmarks]
    exact hN

end IsFramedNormal

end DefectTQFT

end
