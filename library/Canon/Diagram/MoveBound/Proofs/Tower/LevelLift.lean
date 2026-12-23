/-
Lifts of a map of the truncated coned complex on a level of a cone vertex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceSections
import Canon.Lemmas.LowDimensionalTopology.Tower.CuspFlow
import Canon.Lemmas.LowDimensionalTopology.Tower.Frustum

/-!
# Lifts on a level

A map of the plane into the faces under a cone vertex is given with a lift to hyperbolic space in
one horoball of the cusp.  The sections tell by which element each lift on a face is to be moved to
follow it, so the lifts of the straight map on the top level make one lift, which moves with the
group and stays at the weight one half of the label of that horoball, as two horoballs that meet
have one null vector.

## Main definitions

* `LowDimensionalTopology.Tower.levelBase`: the part of a point of a level off the cone vertex.

## Main results

* `LowDimensionalTopology.Tower.IsConedLift.exists_levelLift`.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set Filter Pointwise
open AbstractSimplicialComplex
open scoped MatrixGroups Topology Classical

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The part off the vertex `a` of a point of weight `c` at `a`, brought to sum one. -/
def levelBase {n : ℕ} (a : Fin n) (c : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (1 - c)⁻¹ • (x - c • Pi.single a 1)

/-- It is continuous. -/
theorem continuous_levelBase {n : ℕ} (a : Fin n) (c : ℝ) : Continuous (levelBase a c) :=
  by unfold levelBase; fun_prop

/-- It lies in the face without the vertex. -/
theorem levelBase_mem {n : ℕ} {a : Fin n} {c : ℝ} (hc : c < 1) {s : Finset (Fin n)}
    {x : Fin n → ℝ} (hx : x ∈ closedFace s) (hxa : x a = c) :
    levelBase a c x ∈ closedFace (s.erase a) := by
  have h1 : 0 < 1 - c := sub_pos.2 hc
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · rcases eq_or_ne i a with rfl | hi
    · simp [levelBase, hxa]
    · simpa [levelBase, hi] using mul_nonneg (inv_nonneg.2 h1.le) (hx.1.1 i)
  · simp only [levelBase, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx.1.2, ← Finset.mul_sum,
      Finset.sum_pi_single', if_pos (Finset.mem_univ a), mul_one, inv_mul_cancel₀ h1.ne']
  · rcases eq_or_ne i a with rfl | hia
    · simp [levelBase, hxa]
    · simp [levelBase, hia, hx.2 i fun his => hi (Finset.mem_erase.2 ⟨hia, his⟩)]

/-- A face with a point of such a level keeps a vertex off it. -/
theorem erase_nonempty_of_level {n : ℕ} {a : Fin n} {c : ℝ} (hc : c < 1) {s : Finset (Fin n)}
    {x : Fin n → ℝ} (hx : x ∈ closedFace s) (hxa : x a = c) : (s.erase a).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((levelBase_mem hc hx hxa).1.2.trans_ne one_ne_zero)
  exact ⟨i, mem_of_mem_closedFace_of_ne_zero (levelBase_mem hc hx hxa) hi⟩

namespace IsConedLift

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {C : CuspSystem S k}
  {q₀ : UpperHalfSpace} {R : ℝ} {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
  {A : Finset (Fin n)} {a : Fin k → Fin n} {j : (Fin n → ℝ) → X}
  {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ} (h : IsConedLift C q₀ R K A a j σ z)
include h

/-- A face with a cone vertex has no other, and a face below it. -/
theorem face_erase {s : Finset (Fin n)} (hs : s ∈ K.faces) {i : Fin k} (hi : a i ∈ s)
    (hne : (s.erase (a i)).Nonempty) :
    Disjoint (s.erase (a i)) A ∧ s.erase (a i) ∈ K.faces := by
  refine ⟨Finset.disjoint_left.2 fun v hv hvA => ?_,
    (K.isRelLowerSet_faces hs).2 (Finset.erase_subset _ _) hne⟩
  obtain ⟨hva, hvs⟩ := Finset.mem_erase.1 hv
  exact hva (Finset.card_le_one.1 (h.card_inter_le s hs) v (Finset.mem_inter.2 ⟨hvs, hvA⟩) (a i)
    (Finset.mem_inter.2 ⟨hi, h.cone_eq ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)⟩))

/-- The sections move to the level by the elements that move the vectors. -/
theorem exists_levelSection :
    ∃ Λ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace,
      ∀ (i : Fin k) (c : ℝ), c < 1 → ∀ s ∈ K.faces, a i ∈ s →
        ContinuousOn (fun x => Λ s (levelBase (a i) c x))
          (closedFace s ∩ {x | x (a i) = c}) ∧
        ∀ x ∈ closedFace s, x (a i) = c →
          S.proj (Λ s (levelBase (a i) c x)) = j (levelBase (a i) c x) ∧
          (∀ δ : S.Γ, z s (a i) = lorentzRep δ.1 (cuspVector (C.g i)) →
            Λ s (levelBase (a i) c x) ∈ δ.1 '' highPart (C.g i) 1) ∧
          ∀ u ⊆ s, a i ∈ u → x ∈ closedFace u → ∀ g : S.Γ,
            (∀ v ∈ u, z s v = lorentzRep g.1 (z u v)) →
            Λ s (levelBase (a i) c x) = g.1 (Λ u (levelBase (a i) c x)) := by
  have hex : ∀ s : Finset (Fin n), ∃ γ : S.Γ, ∀ i : Fin k, s ∈ K.faces → a i ∈ s →
      (s.erase (a i)).Nonempty →
      ∀ v ∈ s.erase (a i), z s v = lorentzRep γ.1 (z (s.erase (a i)) v) := by
    intro s
    by_cases hs : s ∈ K.faces ∧ ∃ i, a i ∈ s ∧ (s.erase (a i)).Nonempty
    · obtain ⟨hs, i, hi, hne⟩ := hs
      obtain ⟨γ, hγ⟩ := h.glue s hs _ (Finset.erase_subset (a i) s) hne
      refine ⟨γ, fun i' _ hi' _ => ?_⟩
      have hAmem : ∀ i, a i ∈ A := fun i =>
        h.cone_eq ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
      rw [Finset.card_le_one.1 (h.card_inter_le s hs) (a i') (Finset.mem_inter.2 ⟨hi', hAmem i'⟩)
        (a i) (Finset.mem_inter.2 ⟨hi, hAmem i⟩)]
      exact hγ
    · exact ⟨1, fun i hsK hi hne => absurd ⟨hsK, i, hi, hne⟩ hs⟩
  choose e he using hex
  -- the section of the face below, moved
  let b : Finset (Fin n) → Finset (Fin n) := fun s => s.filter (· ∉ A)
  have hb : ∀ {s}, s ∈ K.faces → ∀ i, a i ∈ s → (s.erase (a i)).Nonempty →
      b s = s.erase (a i) := by
    intro s hs i hi hne
    obtain ⟨hd, -⟩ := h.face_erase hs hi hne
    ext v
    simp only [b, Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun hv => ⟨fun hva => hv.2 (hva ▸ h.cone_eq ▸ Finset.mem_image_of_mem a
      (Finset.mem_univ i)), hv.1⟩, fun hv => ⟨hv.2, fun hvA => ?_⟩⟩
    exact Finset.disjoint_left.1 hd (Finset.mem_erase.2 hv) hvA
  refine ⟨fun s y => (e s).1 (σ (b s) y), fun i c hc s hs hi => ⟨?_, fun x hx hxa => ⟨?_,
    fun δ hδ => ?_, fun u hus hiu hxu g hg => ?_⟩⟩⟩
  · rcases (closedFace s ∩ {x : Fin n → ℝ | x (a i) = c}).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · simp [h0]
    have hne := erase_nonempty_of_level hc hx.1 hx.2
    obtain ⟨hd, hf⟩ := h.face_erase hs hi hne
    simp only [hb hs i hi hne]
    exact (e s).1.continuous.comp_continuousOn ((h.continuousOn_section _ hf hd).comp
      (continuous_levelBase _ _).continuousOn fun y hy => levelBase_mem hc hy.1 hy.2)
  · have hne := erase_nonempty_of_level hc hx hxa
    obtain ⟨hd, hf⟩ := h.face_erase hs hi hne
    rw [S.proj_apply_of_mem (e s).2, hb hs i hi hne]
    exact h.proj_section _ hf hd _ (levelBase_mem hc hx hxa)
  · have hne := erase_nonempty_of_level hc hx hxa
    obtain ⟨hd, hf⟩ := h.face_erase hs hi hne
    show (e s).1 (σ (b s) _) ∈ _
    rw [hb hs i hi hne]
    exact h.horoball _ hf hd i (by rwa [Finset.insert_erase hi]) (e s) δ
      (by rw [Finset.insert_erase hi]; exact he s i hs hi hne)
      (by rw [Finset.insert_erase hi]; exact hδ) (levelBase_mem hc hx hxa)
  · have hne := erase_nonempty_of_level hc hx hxa
    have hne' := erase_nonempty_of_level hc hxu hxa
    obtain ⟨hd, hf⟩ := h.face_erase hs hi hne
    have hu : u ∈ K.faces := (K.isRelLowerSet_faces hs).2 hus ⟨a i, hiu⟩
    obtain ⟨hd', hf'⟩ := h.face_erase hu hiu hne'
    have hsub : u.erase (a i) ⊆ s.erase (a i) := Finset.erase_subset_erase _ hus
    obtain ⟨γ, hγ⟩ := h.glue _ hf _ hsub hne'
    show (e s).1 (σ (b s) _) = g.1 ((e u).1 (σ (b u) _))
    rw [hb hs i hi hne, hb hu i hiu hne',
      h.glue_section _ hf hd _ hsub hne' γ hγ _ (levelBase_mem hc hxu hxa)]
    obtain ⟨v, hv⟩ := hne'
    have hvA : v ∉ A := fun hvA => Finset.disjoint_left.1 hd' hv hvA
    have heq : e s * γ = g * e u := h.element_eq hf' hv hvA (by
      calc lorentzRep (e s * γ).1 (z (u.erase (a i)) v)
          = lorentzRep (e s).1 (lorentzRep γ.1 (z (u.erase (a i)) v)) := by
            rw [Subgroup.coe_mul, map_mul]; rfl
        _ = z s v := by rw [← hγ v hv, ← he s i hs hi hne v (hsub hv)]
        _ = lorentzRep g.1 (z u v) := hg v (Finset.mem_of_mem_erase hv)
        _ = lorentzRep (g * e u).1 (z (u.erase (a i)) v) := by
            rw [he u i hu hiu ⟨v, hv⟩ v hv, Subgroup.coe_mul, map_mul]; rfl)
    exact congrArg (fun δ : S.Γ => δ.1 (σ (u.erase (a i)) (levelBase (a i) c x))) heq

/-- **The lift on a level.**  Over a lift `Λ` of the plane to the horoball `δ` of the cusp, of a map
into the faces under `a i`, the lifts of the straight map on the level `c` make a lift that moves
with `Λ` and stays at the weight one half of the label of that horoball. -/
theorem exists_levelLift {B : S.Γ → (Fin 4 → ℝ) →L[ℝ] ℝ} {τ : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {Cl : Set (Fin 4 → ℝ)} {q : Set S.Γ → Fin 4 → ℝ}
    (hdev : IsDeveloped (lorentzRep.comp S.Γ.subtype) B τ futureCone Cl q)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {Φ : (Fin n → ℝ) → ChainOrbit (labels B '' Cl) → ℝ}
    {ψ : Finset (Fin n) → (Fin n → ℝ) → Fin 4 → ℝ}
    (hψ : ∀ s ∈ K.faces, ContinuousOn (ψ s) (closedFace s ∩ truncation K A c) ∧
      ∀ x ∈ closedFace s ∩ truncation K A c,
        ψ s x ∈ truncatedRegion B τ Cl q ∧ developedPoint B τ Cl q (ψ s x) = Φ x ∧
        ∀ v ∈ A, x v = c → starWeight B τ Cl q (labels B (z s v)) (ψ s x) = 1 / 2)
    (hψg : ∀ s ∈ K.faces, ∀ u ⊆ s, u.Nonempty → ∀ g : S.Γ,
      (∀ v ∈ u, z s v = lorentzRep g.1 (z u v)) → ∀ x ∈ closedFace u ∩ truncation K A c,
        ψ s x = actOnSlice (lorentzRep.comp S.Γ.subtype) τ g (ψ u x))
    (i : Fin k) (em : C(ℂ, Fin n → ℝ))
    (hem : ∀ w, ∃ s ∈ K.faces, Disjoint s A ∧ insert (a i) s ∈ K.faces ∧ em w ∈ closedFace s)
    (Λ : C(ℂ, UpperHalfSpace)) (hΛ : ∀ w, S.proj (Λ w) = j (em w)) {δ : S.Γ}
    (hΛδ : ∀ w, Λ w ∈ δ.1 '' highPart (C.g i) 1) :
    ∃ L : C(ℂ, Fin 4 → ℝ),
      (∀ w, (L w ∈ Cl ∧ L w ∈ futureCone) ∧
        starWeight B τ Cl q (labels B (lorentzRep δ.1 (cuspVector (C.g i)))) (L w) = 1 / 2) ∧
      (∀ w, developedPoint B τ Cl q (L w) =
        Φ (c • Pi.single (a i) (1 : ℝ) + (1 - c) • em w)) ∧
      ∀ v w (γ : S.Γ), em w = em v → Λ w = γ.1 (Λ v) →
        L w = actOnSlice (lorentzRep.comp S.Γ.subtype) τ γ (L v) := by
  set ρ := lorentzRep.comp S.Γ.subtype
  have hρ : ∀ (g : S.Γ) v, ρ g v = lorentzRep g.1 v := fun g v => rfl
  obtain ⟨Λs, hΛs⟩ := h.exists_levelSection
  have hAmem : a i ∈ A := h.cone_eq ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
  -- the map to the level
  let γc : C(ℂ, Fin n → ℝ) :=
    ⟨fun w => c • Pi.single (a i) (1 : ℝ) + (1 - c) • em w, by fun_prop⟩
  have hema : ∀ w, em w (a i) = 0 := fun w => by
    obtain ⟨s, -, hd, -, hws⟩ := hem w
    exact hws.2 _ fun hs => Finset.disjoint_left.1 hd hs hAmem
  have hγc : ∀ w, γc w ∈ truncation K A c ∧ γc w (a i) = c := by
    intro w
    obtain ⟨s, hs, hd, his, hws⟩ := hem w
    have hmem : γc w ∈ closedFace (insert (a i) s) :=
      convex_closedFace _ (single_mem_closedFace (Finset.mem_insert_self _ _))
        (closedFace_mono (Finset.subset_insert _ _) hws) hc.1.le (sub_nonneg.2 hc.2.le) (by ring)
    have hval : γc w (a i) = c := by simp [γc, hema w]
    refine ⟨⟨closedFace_subset_realization K his hmem, fun v hv => ?_⟩, hval⟩
    rcases eq_or_ne v (a i) with rfl | hva
    · exact hval.le
    · rw [hmem.2 v fun hvs => (Finset.mem_insert.1 hvs).elim hva
        fun hvs => Finset.disjoint_left.1 hd hvs hv]
      exact hc.1.le
  let F := {s : Finset (Fin n) // s ∈ K.faces ∧ a i ∈ s}
  let piece : F → Set ℂ := fun s => γc ⁻¹' closedFace s.1
  have hpiece : ∀ (s : F) {w}, w ∈ piece s →
      γc w ∈ closedFace s.1 ∩ truncation K A c := fun s w hw => ⟨hw, (hγc w).1⟩
  have hcover : ∀ w, ∃ s : F, w ∈ piece s := fun w => by
    obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 (hγc w).1.1
    exact ⟨⟨s, hs, mem_of_mem_closedFace_of_ne_zero hws ((hγc w).2.trans_ne hc.1.ne')⟩, hws⟩
  have hclosed : ∀ s : F, IsClosed (piece s) := fun s =>
    (isClosed_closedFace _).preimage γc.continuous
  let base : ℂ → Fin n → ℝ := fun w => levelBase (a i) c (γc w)
  have hproj : ∀ (s : F) {w}, w ∈ piece s → S.proj (Λs s.1 (base w)) = j (base w) :=
    fun s w hw => ((hΛs i c hc.2 s.1 s.2.1 s.2.2).2 _ hw (hγc w).2).1
  have hΛc : ∀ s : F, ContinuousOn (fun w => Λs s.1 (base w)) (piece s) := fun s =>
    (hΛs i c hc.2 s.1 s.2.1 s.2.2).1.comp γc.continuous.continuousOn
      fun w hw => ⟨hw, (hγc w).2⟩
  have hbase : ∀ w, base w = em w := fun w => by
    simp [base, γc, levelBase, smul_smul, inv_mul_cancel₀ (sub_pos.2 hc.2).ne']
  -- the element of a point in a piece
  have hel : ∀ (s : F) {w}, w ∈ piece s → ∃ g : S.Γ, g.1 (Λs s.1 (base w)) = Λ w := fun s w hw => by
    obtain ⟨g, hg, hgw⟩ := (S.proj_eq_iff_exists_mem).1
      ((hproj s hw).trans ((congrArg j (hbase w)).trans (hΛ w).symm))
    exact ⟨⟨g, hg⟩, hgw⟩
  have hfree : ∀ {g g' : S.Γ} {p : UpperHalfSpace}, g.1 p = g'.1 p → g = g' := fun {g g' p} he =>
    (inv_mul_eq_one.1 (Subtype.ext (S.free _ (g'⁻¹ * g).2 p (by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, he]
      exact g'.1.symm_apply_apply p)))).symm
  choose sel hsel using hcover
  choose elt helt using fun w => hel (sel w) (hsel w)
  have hindep : ∀ (s : F) {w}, w ∈ piece s → ∀ g : S.Γ, g.1 (Λs s.1 (base w)) = Λ w →
      actOnSlice ρ τ g (ψ s.1 (γc w)) =
        actOnSlice ρ τ (elt w) (ψ (sel w).1 (γc w)) := by
    intro s w hw g hg
    set u := s.1 ∩ (sel w).1
    have hiu : a i ∈ u := Finset.mem_inter.2 ⟨s.2.2, (sel w).2.2⟩
    have hwu : γc w ∈ closedFace u := ⟨hw.1, fun v hv => by
      rw [Finset.mem_inter, not_and_or] at hv
      exact hv.elim (hw.2 v) ((hsel w).2 v)⟩
    have hu := (K.isRelLowerSet_faces s.2.1).2 Finset.inter_subset_left ⟨a i, hiu⟩
    obtain ⟨g₁, hg₁⟩ := h.glue s.1 s.2.1 u Finset.inter_subset_left ⟨a i, hiu⟩
    obtain ⟨g₂, hg₂⟩ := h.glue _ (sel w).2.1 u Finset.inter_subset_right ⟨a i, hiu⟩
    have e₁ := ((hΛs i c hc.2 s.1 s.2.1 s.2.2).2 _ hw (hγc w).2).2.2 u Finset.inter_subset_left
      hiu hwu g₁ hg₁
    have e₂ := ((hΛs i c hc.2 _ (sel w).2.1 (sel w).2.2).2 _ (hsel w) (hγc w).2).2.2 u
      Finset.inter_subset_right hiu hwu g₂ hg₂
    have hmem : ψ u (γc w) ∈ Cl := ((hψ u hu).2 _ ⟨hwu, (hγc w).1⟩).1.1
    rw [hψg s.1 s.2.1 u Finset.inter_subset_left ⟨a i, hiu⟩ g₁ hg₁ _ ⟨hwu, (hγc w).1⟩,
      hψg _ (sel w).2.1 u Finset.inter_subset_right ⟨a i, hiu⟩ g₂ hg₂ _ ⟨hwu, (hγc w).1⟩,
      ← hdev.act_mul hmem, ← hdev.act_mul hmem]
    have hkey : g * g₁ = elt w * g₂ := hfree (p := Λs u (base w)) (by
      rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, Subgroup.coe_mul, IsometryEquiv.mul_apply]
      exact ((congrArg g.1 e₁).symm.trans hg).trans
        ((helt w).symm.trans (congrArg (elt w).1 e₂)))
    rw [hkey]
  let L : ℂ → Fin 4 → ℝ := fun w => actOnSlice ρ τ (elt w) (ψ (sel w).1 (γc w))
  have hLc : Continuous L := by
    rw [← continuousOn_univ, show (univ : Set ℂ) = ⋃ s : F, piece s from
      (eq_univ_of_forall fun w => mem_iUnion.2 ⟨sel w, hsel w⟩).symm]
    refine (locallyFinite_of_finite _).continuousOn_iUnion hclosed fun s w hw => ?_
    obtain ⟨g, hg⟩ := hel s hw
    have hcG : Continuous fun w' : piece s => g.1 (Λs s.1 (base w'.1)) :=
      g.1.continuous.comp (hΛc s).domRestrict
    have hev : ∀ᶠ w' in 𝓝[piece s] w, g.1 (Λs s.1 (base w')) = Λ w' := by
      rw [eventually_nhdsWithin_iff]
      obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1
        (S.proj_isCoveringMap.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hcG
          (Λ.continuous.comp continuous_subtype_val) (funext fun w' : piece s => by
            show S.proj (g.1 _) = S.proj (Λ w'.1)
            rw [S.proj_apply_of_mem g.2, hproj s w'.2, hΛ, hbase]))
      filter_upwards [hO.mem_nhds (show w ∈ O from
        (Set.ext_iff.1 hOeq ⟨w, hw⟩).2 hg)] with w' hw' hmem
      exact (Set.ext_iff.1 hOeq ⟨w', hmem⟩).1 hw'
    have hcψ : ContinuousWithinAt (fun w' => actOnSlice ρ τ g (ψ s.1 (γc w'))) (piece s) w := by
      have hin : ContinuousOn (fun w' => ψ s.1 (γc w')) (piece s) :=
        (hψ s.1 s.2.1).1.comp γc.continuous.continuousOn fun w' hw' => hpiece s hw'
      have hout : ContinuousOn (fun w' => ρ g (ψ s.1 (γc w'))) (piece s) :=
        (ρ g).continuous.comp_continuousOn hin
      refine ((τ.continuous.comp_continuousOn hout).inv₀ fun w' hw' h0 => ?_).smul hout w hw
      have := hdev.time_eq _ (hdev.act_mem g _ ((hψ s.1 s.2.1).2 _ (hpiece s hw')).1.1)
      simp only [Function.comp_apply] at h0
      simp [h0] at this
    refine hcψ.congr_of_eventuallyEq ?_ (hindep s hw g hg).symm
    filter_upwards [hev, self_mem_nhdsWithin] with w' hw' hmem using (hindep s hmem g hw').symm
  -- the label of the horoball at a point
  have hLspec : ∀ w, L w ∈ truncatedRegion B τ Cl q ∧
      starWeight B τ Cl q (labels B (lorentzRep δ.1 (cuspVector (C.g i)))) (L w) = 1 / 2 ∧
      developedPoint B τ Cl q (L w) = Φ (γc w) := by
    intro w
    obtain ⟨hreg, hdevx, hsw⟩ := (hψ _ (sel w).2.1).2 _ (hpiece (sel w) (hsel w))
    refine ⟨hdev.act_mem_truncatedRegion _ hreg, ?_,
      (hdev.developedPoint_act hreg.1 _).trans hdevx⟩
    obtain ⟨δs, hδs, -⟩ := h.cusp _ (sel w).2.1 i (sel w).2.2
    have hin := ((hΛs i c hc.2 _ (sel w).2.1 (sel w).2.2).2 _ (hsel w) (hγc w).2).2.1 δs hδs
    have hvec := (eq_and_lorentzRep_cuspVector C (δ := elt w * δs) (p := Λ w) (by
      obtain ⟨p, hp, hpw⟩ := hin
      refine ⟨p, hp, ?_⟩
      rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, hpw]
      exact helt w) (hΛδ w)).2
    have hlab : labels B (lorentzRep δ.1 (cuspVector (C.g i))) =
        elt w • labels B (z (sel w).1 (a i)) := by
      rw [← hdev.labelSpace.labels_map, hρ, hδs, ← hvec, Subgroup.coe_mul, map_mul]
      rfl
    rw [hlab, hdev.starWeight_act _ hreg.1]
    exact hsw _ hAmem (hγc w).2
  refine ⟨⟨L, hLc⟩, fun w => ⟨⟨(hLspec w).1.1,
    hdev.mem_future_of_mem_truncatedRegion (hLspec w).1⟩, (hLspec w).2.1⟩,
    fun w => (hLspec w).2.2, fun v w γ hvw hΛvw => ?_⟩
  have hγvw : γc v = γc w :=
    congrArg (fun x => c • Pi.single (a i) (1 : ℝ) + (1 - c) • x) hvw.symm
  have hLw : L w = actOnSlice ρ τ γ (L v) := by
    have hwv : w ∈ piece (sel v) := by
      show γc w ∈ closedFace _
      rw [← hγvw]
      exact hsel v
    have hmem : ψ (sel v).1 (γc v) ∈ Cl :=
      ((hψ _ (sel v).2.1).2 _ (hpiece (sel v) (hsel v))).1.1
    show actOnSlice ρ τ (elt w) _ = actOnSlice ρ τ γ (actOnSlice ρ τ (elt v) _)
    rw [← hdev.act_mul hmem, ← hindep (sel v) hwv (γ * elt v) ?_, hγvw]
    rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, show base w = base v from
      congrArg (levelBase (a i) c) hγvw.symm, helt v, hΛvw]
  exact hLw

end IsConedLift

end LowDimensionalTopology.Tower
