/-
Gluing strands and the part with a given number of vertices.
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.CanonicalLiftTurn
import Canon.Lemmas.FiniteTypeFoundations.Join.SideBySide
import Canon.Lemmas.FiniteTypeFoundations.QTangle.VertexFiltration

/-!
# Gluing strands and the part with a given number of vertices

For chord diagrams which, read as Jacobi diagrams, have at least `n` vertices, the part with `n`
vertices forgets the orders of the legs. So it only sees to which component a glued strand
belongs and whether it is turned.

## Main results

* `FiniteTypeFoundations.openVertexPart_turn`: turned strands change the signs of their colours.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ}

/-- Joining intervals renames the colours of the part with `n` vertices. -/
theorem keep_vertexCount_symm_joinSpace {c : X → List Y}
    (hc : IsJoining (skeletonKinds fun _ : Y => false) (skeletonKinds fun _ : X => false) c)
    (o : Y → X) (ho : ∀ x, ∀ y ∈ c x, o y = x)
    {u : TangleSpace ℚ (skeletonKinds fun _ : Y => false)} (hu : u ∈ vertexSpan Y n) :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n)
        (ofOpenSpace X (intervalEquiv.symm (joinSpace ℚ hc u))) =
      DiagramSpace.recolour ℚ o (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n)
        (ofOpenSpace Y (intervalEquiv.symm u))) := by
  induction hu using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul r a _ ha => simp only [map_smul, ha]
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    rw [joinSpace_of, keep_vertexCount_intervalEquiv_symm_of n (D.join c hc.toIsCutting) hD,
      keep_vertexCount_intervalEquiv_symm_of n D hD, apply_ite (DiagramSpace.recolour ℚ o),
      map_zero, DiagramSpace.recolour_of]
    refine if_congr Iff.rfl (congrArg _ (funext fun l => ?_)) rfl
    obtain ⟨x, hx⟩ := hc.toIsCutting.cover (D.site l)
    rw [(D.join c hc.toIsCutting).site_eq_of_mem
      (List.mem_flatMap.mpr ⟨_, hx, D.mem_legs_site l⟩)]
    exact (ho x _ hx).symm

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- Joining intervals keeps the number of vertices. -/
theorem joinSpace_mem_vertexSpan {c : X → List Y}
    (hc : IsJoining (skeletonKinds fun _ : Y => false) (skeletonKinds fun _ : X => false) c)
    {u : TangleSpace ℚ (skeletonKinds fun _ : Y => false)} (hu : u ∈ vertexSpan Y n) :
    joinSpace ℚ hc u ∈ vertexSpan X n := by
  induction hu using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    rw [joinSpace_of]
    exact of_mem_vertexSpan (D := D.join c hc.toIsCutting) hD

omit [Fintype X] in
/-- Turning keeps the number of vertices. -/
theorem turn_mem_chordVertexSpan (r : X → Bool) {a : ChordAlgebra ℚ X}
    (ha : a ∈ chordVertexSpan X n) :
    ChordAlgebra.glue ℚ (fun x : X => (x, 0)) r a ∈ chordVertexSpan X n := by
  rw [chordVertexSpan, Submodule.mem_comap] at ha ⊢
  rw [chordsToJacobi_turn]
  generalize chordsToJacobi ℚ (fun _ : X => false) a = u at ha
  induction ha using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    rw [turnTangle_of]
    exact Submodule.smul_mem _ _ (of_mem_vertexSpan (D := turnDiagram r D) hD)

/-- **Turned strands change the signs of their colours** in the part with `n` vertices. -/
theorem openVertexPart_turn (r : X → Bool) {a : ChordAlgebra ℚ X}
    (ha : a ∈ chordVertexSpan X n) :
    openVertexPart X n (ChordAlgebra.glue ℚ (fun x : X => (x, 0)) r a) =
      DiagramSpace.mix (turnColours r) (openVertexPart X n a) := by
  rw [openVertexPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, chordsToJacobi_turn]
  change DiagramSpace.keep ℚ _ (ofOpenSpace X (intervalEquiv.symm _)) =
    DiagramSpace.mixHom (turnColours r)
      (DiagramSpace.keep ℚ _ (ofOpenSpace X (intervalEquiv.symm _)))
  rw [chordVertexSpan, Submodule.mem_comap] at ha
  generalize chordsToJacobi ℚ (fun _ : X => false) a = u at ha
  induction ha using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul c a _ ha => simp only [map_smul, ha]
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    rw [turnTangle_of, map_smul, map_smul, map_smul,
      keep_vertexCount_intervalEquiv_symm_of n (turnDiagram r D) hD,
      keep_vertexCount_intervalEquiv_symm_of n D hD,
      apply_ite (DiagramSpace.mixHom (turnColours r)),
      map_zero, smul_ite, smul_zero, DiagramSpace.mixHom_of]
    refine if_congr Iff.rfl ?_ rfl
    classical
    rw [Finset.sum_eq_single (a := D.site)]
    · simp [turnColours, turnWeight, funext (site_turnDiagram r D)]
      rfl
    · intro f _ hf
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hf
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [turnColours, hl]), zero_smul]
    · simp

/-- Adding strands without chords adds colours to the part with `n` vertices. -/
theorem openVertexPart_pull {e : Y → X} (he : Function.Injective e) {f : X → Option Y}
    (hf : ∀ x y, f x = some y ↔ e y = x) {a : ChordAlgebra ℚ Y} (ha : a ∈ chordVertexSpan Y n) :
    ChordAlgebra.pull ℚ f a ∈ chordVertexSpan X n ∧
      openVertexPart X n (ChordAlgebra.pull ℚ f a) =
        DiagramSpace.recolour ℚ e (openVertexPart Y n a) := by
  rw [openVertexPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    chordVertexSpan, Submodule.mem_comap, chordsToJacobi_pull_embed he hf]
  refine ⟨joinSpace_mem_vertexSpan _ ha,
    keep_vertexCount_symm_joinSpace (isJoining_embedPieces e) e (fun x y hy => ?_) ha⟩
  simp only [embedPieces, Finset.mem_toList, Finset.mem_filter] at hy
  exact hy.2

omit [Fintype Y] [DecidableEq Y] in
/-- On turned colours alone the part of degree `d` with `n` vertices changes by `(-1) ^ n`. -/
theorem mix_turnColours_recolour (r : X → Bool) {e : Y → X} (hr : ∀ y, r (e y) = true) {d : ℕ}
    {x : DiagramSpace ℚ Y} (hx : x ∈ DiagramSpace.degreePart ℚ Y d) :
    DiagramSpace.mix (turnColours r) (DiagramSpace.recolour ℚ e
        (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n) x)) =
      (-1 : ℚ) ^ n • DiagramSpace.recolour ℚ e
        (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n) x) := by
  classical
  change DiagramSpace.mixHom (turnColours r) _ = _
  refine DiagramSpace.degreePart_induction (P := fun x =>
    DiagramSpace.mixHom (turnColours r) (DiagramSpace.recolour ℚ e
        (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n) x)) =
      (-1 : ℚ) ^ n • DiagramSpace.recolour ℚ e
        (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable n) x)) hx (by simp)
    (fun p L _ _ G col hp => ?_)
    (fun u v hu hv => by simp only [map_add, smul_add, hu, hv])
    (fun c u hu => by simp only [map_smul, hu, smul_comm c])
  rw [DiagramSpace.keep_of]
  split_ifs with hn
  swap
  · simp
  rw [DiagramSpace.recolour_of, DiagramSpace.mixHom_of, Finset.sum_eq_single (a := e ∘ col)]
  · rw [Nat.card_fin] at hn
    subst hn
    congr 1
    simp only [turnColours, Function.comp_apply, hr, Pi.single_eq_same, if_true,
      Finset.prod_const, Finset.card_univ]
    rw [show Fintype.card L = 2 * d - p by omega, show (-1 : ℚ) ^ (2 * d - p) = (-1) ^ p from ?_]
    rcases Nat.even_or_odd p with h | h
    · rw [h.neg_one_pow, Even.neg_one_pow (Nat.even_sub (by omega) |>.mpr (by simp [h]))]
    · rw [h.neg_one_pow, Odd.neg_one_pow (Nat.Even.sub_odd (by omega) (even_two_mul d) h)]
  · intro f _ hf
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hf
    rw [Finset.prod_eq_zero (Finset.mem_univ l)
      (by simpa [turnColours] using Pi.single_eq_of_ne hl _), zero_smul]
  · simp

end FiniteTypeFoundations

end
