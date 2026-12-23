/-
The straight cover of hyperbolic space that a coned lift of a piece gives.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ConedCombination
import Canon.Diagram.MoveBound.Proofs.Tower.OrbitVertices
import Canon.Diagram.MoveBound.Proofs.Tower.PieceChain
import Canon.Diagram.MoveBound.Proofs.Tower.PieceLabels
import Canon.Lemmas.LowDimensionalTopology.Tower.Developed

/-!
# The straight cover of a piece

The lifts of the tetrahedra of a piece, with their vertices moved to the orbit, and the cones on
its boundary triangles to the null vectors of the cusps cover the future cone up to the group.

## Main results

* `LowDimensionalTopology.Tower.IsConedLift.exists_straightCover`: the straight cover.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set AbstractSimplicialComplex
open SingularSubdivision
open scoped MatrixGroups

noncomputable section

universe u

namespace LowDimensionalTopology.Tower

/-- The values of a list with one entry appended. -/
theorem image_univ_snoc {α : Type*} [DecidableEq α] {m : ℕ} (g : Fin m → α) (x : α) :
    Finset.univ.image (Fin.snoc g x : Fin (m + 1) → α) = insert x (Finset.univ.image g) :=
  Finset.coe_injective (by simp [Fin.range_snoc])

namespace IsConedLift

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {C : CuspSystem S k} {q₀ : UpperHalfSpace} {R : ℝ} {n : ℕ}
  {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {a : Fin k → Fin n}
  {j : (Fin n → ℝ) → X} {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ}
  (hl : IsConedLift C q₀ R K A a j σ z)

section Lift

variable {P : Set (EuclideanSpace ℝ (Fin 3))} {vtx : Fin n → EuclideanSpace ℝ (Fin 3)}
  {jP : C(↥P, X)} (hjP : ∀ x : P, ∀ s ∈ K.faces, Disjoint s A → ∀ w ∈ closedFace s,
    ∑ i, w i • vtx i = x.1 → j w = jP x)
include hl hjP

open scoped Classical in
/-- A simplex of the piece lifts by the section of its face. -/
theorem exists_sectionLift (hvtx : InjOn vtx {i | i ∉ A}) {s : Finset (Fin n)} (hs : s ∈ K.faces)
    (hd : Disjoint s A) {m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (h : convexHull ℝ (range u) ⊆ P) (hu : s.image vtx = Finset.univ.image u) :
    ∃ (idx : Fin (m + 1) → Fin n) (F : C(Splx m, UpperHalfSpace)),
      Finset.univ.image idx = s ∧ (∀ t, ∃ x ∈ closedFace s, F t = σ s x) ∧
      (projMap S).comp F = jP.comp (affineSimplexIn u h) ∧
      ∀ l, F (stdSimplex.vertex l) = σ s (Pi.single (idx l) 1) := by
  have hmem : ∀ l, ∃ v ∈ s, vtx v = u l := fun l =>
    Finset.mem_image.1 (hu ▸ Finset.mem_image_of_mem u (Finset.mem_univ l))
  choose idx hidx hidxu using hmem
  let w : C(Splx m, Fin n → ℝ) :=
    ⟨fun t => ∑ l, t l • Pi.single (idx l) 1, continuous_finsetSum _ fun l _ =>
      (Continuous.comp (g := fun t : Fin (m + 1) → ℝ => t l) (continuous_apply l)
        continuous_subtype_val).smul continuous_const⟩
  have hw : ∀ t, w t ∈ closedFace s := fun t => by
    refine ⟨(convex_stdSimplex ℝ (Fin n)).sum_mem (fun l _ => stdSimplex.zero_le t l)
      (stdSimplex.sum_eq_one t) fun l _ => single_mem_stdSimplex ℝ (idx l), fun i hi => ?_⟩
    show (∑ l, t l • Pi.single (M := fun _ => ℝ) (idx l) 1 : Fin n → ℝ) i = 0
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : i ≠ idx l := fun e => hi (e ▸ hidx l)
    simp [this]
  have hpt : ∀ t, ∑ i, w t i • vtx i = (affineSimplexIn u h t).1 := fun t => by
    have hlin := map_sum (Fintype.linearCombination ℝ vtx)
      (fun l => t l • Pi.single (M := fun _ => ℝ) (idx l) 1) Finset.univ
    rw [Fintype.linearCombination_apply] at hlin
    show ∑ i, (∑ l, t l • Pi.single (M := fun _ => ℝ) (idx l) 1 : Fin n → ℝ) i • vtx i = _
    rw [hlin, affineSimplexIn_apply]
    exact Finset.sum_congr rfl fun l _ => by
      rw [map_smul, Fintype.linearCombination_apply_single, one_smul, hidxu l]
  refine ⟨idx, ⟨fun t => σ s (w t), (hl.continuousOn_section s hs hd).comp_continuous
    w.continuous hw⟩, ?_, fun t => ⟨w t, hw t, rfl⟩, ContinuousMap.ext fun t => ?_, fun l => ?_⟩
  · refine Finset.Subset.antisymm (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hv
      exact hidx l
    · obtain ⟨l, -, hl'⟩ := Finset.mem_image.1 (hu ▸ Finset.mem_image_of_mem vtx hv)
      exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, hvtx
        (Finset.disjoint_left.1 hd (hidx l)) (Finset.disjoint_left.1 hd hv)
        ((hidxu l).trans hl')⟩
  · exact (hl.proj_section s hs hd _ (hw t)).trans (hjP _ s hs hd _ (hw t) (hpt t))
  · refine congrArg (σ s) ?_
    show ∑ i, (stdSimplex.vertex l : Splx m) i • Pi.single (M := fun _ => ℝ) (idx i) 1 = _
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ l) h)]
    simp

open scoped Classical in
/-- A boundary triangle of the piece lifts into the horoball of its cone vertex. -/
theorem exists_horoballLift (hvtx : InjOn vtx {i | i ∉ A}) {φ : UpperHalfSpace → UpperHalfSpace}
    (hφ : ∀ g ∈ S.Γ, ∀ p, φ (g p) = g (φ p))
    (hφv : ∀ s ∈ K.faces, Disjoint s A → ∀ v ∈ s,
      toHyperboloid (φ (σ s (Pi.single v 1))) = z s v)
    {s : Finset (Fin n)} (hs : s ∈ K.faces) (hd : Disjoint s A) {c : Fin k}
    (hc : insert (a c) s ∈ K.faces) (u : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (h : convexHull ℝ (range u) ⊆ P) (hu : s.image vtx = Finset.univ.image u) :
    ∃ (idx : Fin 3 → Fin n) (δ : S.Γ) (F : C(Splx 2, UpperHalfSpace)),
      Finset.univ.image idx = s ∧ range F ⊆ highPart (C.g c) 1 ∧
      (projMap S).comp F = jP.comp (affineSimplexIn u h) ∧
      z (insert (a c) s) (a c) = lorentzRep δ.1 (cuspVector (C.g c)) ∧
      ∀ l, lorentzRep δ.1 (toHyperboloid (φ (F (stdSimplex.vertex l)))) =
        z (insert (a c) s) (idx l) := by
  obtain ⟨idx, G, hidx, hG, hGp, hGv⟩ := hl.exists_sectionLift hjP hvtx hs hd u h hu
  obtain ⟨γ, hγ⟩ := hl.glue _ hc s (Finset.subset_insert _ _)
    ⟨idx 0, hidx ▸ Finset.mem_image_of_mem idx (Finset.mem_univ 0)⟩
  obtain ⟨δ, hδ, -⟩ := hl.cusp _ hc c (Finset.mem_insert_self _ _)
  have happ : ∀ t, (isometryMap (δ⁻¹ * γ : S.Γ).1).comp G t = δ.1.symm (γ.1 (G t)) := fun t => rfl
  refine ⟨idx, δ, (isometryMap (δ⁻¹ * γ : S.Γ).1).comp G, hidx, range_subset_iff.2 fun t => ?_,
    ?_, hδ, fun l => ?_⟩
  · obtain ⟨x, hx, hxt⟩ := hG t
    obtain ⟨p, hp, hpe⟩ := hl.horoball s hs hd c hc γ δ hγ hδ hx
    rw [happ, hxt, ← show δ.1 p = γ.1 (σ s x) from hpe, δ.1.symm_apply_apply]
    exact hp
  · rw [← hGp]
    exact ContinuousMap.ext fun t => S.proj_apply_of_mem (δ⁻¹ * γ : S.Γ).2 (G t)
  · have hv : idx l ∈ s := hidx ▸ Finset.mem_image_of_mem idx (Finset.mem_univ l)
    have h1 : φ ((isometryMap (δ⁻¹ * γ : S.Γ).1).comp G (stdSimplex.vertex l)) =
        δ.1.symm (γ.1 (φ (G (stdSimplex.vertex l)))) := hφ _ (δ⁻¹ * γ : S.Γ).2 _
    rw [h1, lorentzRep_toHyperboloid, δ.1.apply_symm_apply, ← lorentzRep_toHyperboloid, hGv,
      hφv s hs hd _ hv, ← hγ _ hv]

end Lift

include hl

open scoped Classical in
/-- **The straight cover of a piece.**  The lifts of the simplices of a piece and the cones on its
boundary to the cusps are a straight cover, and the elements near them move the base point a
bounded distance. -/
theorem exists_straightCover
    (hg : ∀ c, ∃ g ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g c)), dist (g.1 q₀) q₀ ≤ R)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hT : ∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier P ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hc : IsPreconnected (interior P)) (hne : (interior P).Nonempty)
    {vtx : Fin n → EuclideanSpace ℝ (Fin 3)} (hvtx : InjOn vtx {i | i ∉ A})
    (hfaces : ∀ s, Disjoint s A → (s ∈ K.faces ↔ s.image vtx ∈ T))
    (hcone : ∀ s ∈ K.faces, Disjoint s A →
      convexHull ℝ (s.image vtx : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier P →
      ∃ c, insert (a c) s ∈ K.faces)
    (hall : ∀ c, ∃ s ∈ K.faces, Disjoint s A ∧ insert (a c) s ∈ K.faces ∧ s.card = 3)
    (hvert : ∀ s' ∈ T, ∃ s ∈ K.faces, Disjoint s A ∧ s.image vtx = s')
    (jP : C(↥P, X)) (hjP : ∀ x : P, ∀ s ∈ K.faces, Disjoint s A → ∀ w ∈ closedFace s,
      ∑ i, w i • vtx i = x.1 → j w = jP x)
    (hemb : Topology.IsEmbedding jP)
    (hopen : ∀ U : Set P, IsOpen U → U ⊆ Subtype.val ⁻¹' interior P → IsOpen (jP '' U))
    (hcore : ∀ p ∉ cuspRegion S C.g 1, p ∈ jP '' (Subtype.val ⁻¹' interior P)) :
    ∃ (t : ℕ) (z' : Fin t → Fin 4 → Fin 4 → ℝ) (Pf : Fin t → Finset (Fin 4)) (g₀ : Fin t → S.Γ),
      t ≤ (n + 4) ^ 4 ∧
      IsStraightCover (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) futureCone z' Pf g₀ ∧
      (∀ b, ∀ i ∉ Pf b, ∃ c, ∃ δ : S.Γ, z' b i = lorentzRep δ.1 (cuspVector (C.g c))) ∧
      (∀ c, ∃ b, ∃ i ∉ Pf b, ∃ δ : S.Γ, z' b i = lorentzRep δ.1 (cuspVector (C.g c))) ∧
      ∀ b, ∀ γ ∈ nearElements (distanceForm S.Γ q₀) (z' b) (Pf b) (g₀ b),
        dist (γ.1 q₀) q₀ ≤ 4 * R := by
  -- the orbit map of the vertices
  have hvP : ∀ v ∉ A, ∃ hv : vtx v ∈ P, j (Pi.single v 1) = jP ⟨vtx v, hv⟩ := fun v hv => by
    have hd : Disjoint ({v} : Finset (Fin n)) A := Finset.disjoint_singleton_left.2 hv
    have hvT : ({v} : Finset (Fin n)).image vtx ∈ T := (hfaces _ hd).1 (K.singleton_mem v)
    have hv' : vtx v ∈ P := hP ▸ mem_biUnion hvT (subset_convexHull ℝ _ (by simp))
    refine ⟨hv', hjP ⟨_, hv'⟩ _ (K.singleton_mem v) hd _ ⟨single_mem_stdSimplex ℝ v, fun i hi =>
      by simp [Finset.mem_singleton.not.1 hi]⟩ ?_⟩
    rw [Finset.sum_eq_single v (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ v) h),
      Pi.single_eq_same, one_smul]
  obtain ⟨φ, hφ, hφv⟩ := hl.exists_orbitMap fun v w hv hw e => by
    obtain ⟨hv', ev⟩ := hvP v hv
    obtain ⟨hw', ew⟩ := hvP w hw
    exact hvtx hv hw (congrArg Subtype.val (hemb.injective (ev ▸ ew ▸ e)))
  -- the chain and its boundary in the horoballs
  obtain ⟨c₁, hsupp, hbdry, hclass⟩ := exists_pieceChain S hT hint hP hfr hc hne jP hemb hopen
  have hlift : ∀ τ ∈ (sbdry X 2 c₁).support, ∃ (s : Finset (Fin n)) (c : Fin k)
      (idx : Fin 3 → Fin n) (δ : S.Γ) (F : C(Splx 2, UpperHalfSpace)),
      Disjoint s A ∧ insert (a c) s ∈ K.faces ∧ Finset.univ.image idx = s ∧
      range F ⊆ highPart (C.g c) 1 ∧ (projMap S).comp F = τ ∧
      z (insert (a c) s) (a c) = lorentzRep δ.1 (cuspVector (C.g c)) ∧
      ∀ l, lorentzRep δ.1 (toHyperboloid (φ (F (stdSimplex.vertex l)))) =
        z (insert (a c) s) (idx l) := by
    intro τ hτ
    obtain ⟨u, h, huT, huf, rfl⟩ := hbdry τ hτ
    obtain ⟨s, hs, hd, hu⟩ := hvert _ huT
    obtain ⟨c, hcs⟩ := hcone s hs hd (by simpa [hu] using huf)
    obtain ⟨idx, δ, F, h1, h2, h3, h4, h5⟩ :=
      hl.exists_horoballLift hjP hvtx hφ hφv hs hd hcs u h hu
    exact ⟨s, c, idx, δ, F, hd, hcs, h1, h2, h3, h4, h5⟩
  have hbd : ∀ τ ∈ (sbdry X 2 c₁).support, ∃ i, ∃ F : C(Splx 2, UpperHalfSpace),
      range F ⊆ highPart (C.g i) 1 ∧ (projMap S).comp F = τ := fun τ hτ => by
    obtain ⟨_, c, _, _, F, -, -, -, hF, hFτ, -⟩ := hlift τ hτ
    exact ⟨c, F, hF, hFτ⟩
  -- the index
  let I := {f : Fin 4 → Fin n // Finset.univ.image f ∈ K.faces ∧ ∀ i, i ≠ 3 → f i ∉ A}
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let Z : I → Fin 4 → Fin 4 → ℝ := fun f i => z (Finset.univ.image f.1) (f.1 i)
  let PF : I → Finset (Fin 4) := fun f => Finset.univ.filter fun i => f.1 i ∉ A
  have hPF : ∀ {f : I} {i}, i ∈ PF f ↔ f.1 i ∉ A := fun {f i} => by simp [PF]
  have hcusp : ∀ (f : I), ∀ i ∉ PF f,
      i = 3 ∧ ∃ c, ∃ δ : S.Γ, Z f i = lorentzRep δ.1 (cuspVector (C.g c)) := fun f i hi => by
    rw [hPF, not_not] at hi
    refine ⟨by_contra fun h => f.2.2 i h hi, ?_⟩
    have hi' : f.1 i ∈ Finset.univ.image a := by
      rw [← hl.cone_eq]
      exact hi
    obtain ⟨c, -, hca⟩ := Finset.mem_image.1 hi'
    have hmem : a c ∈ Finset.univ.image f.1 := by
      rw [hca]
      exact Finset.mem_image_of_mem f.1 (Finset.mem_univ i)
    obtain ⟨δ, hδ, -⟩ := hl.cusp _ f.2.1 c hmem
    exact ⟨c, δ, (congrArg (z _) hca.symm).trans hδ⟩
  have hR : ∀ f : I, 0 ≤ R := fun f => by
    obtain ⟨γ, -, h⟩ := hl.vertex _ f.2.1 (f.1 0) (Finset.mem_image_of_mem f.1 (Finset.mem_univ 0))
      (f.2.2 0 (by decide))
    exact dist_nonneg.trans h
  have hG : ∀ f : I, ∃ g₀ : S.Γ, (∀ i ∉ PF f, g₀ ∈ labels (distanceForm S.Γ q₀) (Z f i)) ∧
      dist (g₀.1 q₀) q₀ ≤ 2 * R := fun f => by
    by_cases h3 : f.1 3 ∈ A
    · obtain ⟨g, hg', hgR⟩ := hl.exists_near_label hg f.2.1
        (Finset.mem_image_of_mem f.1 (Finset.mem_univ 3)) h3
      exact ⟨g, fun i hi => (hcusp f i hi).1.symm ▸ hg', hgR⟩
    · refine ⟨1, fun i hi => ?_, ?_⟩
      · obtain ⟨rfl, -⟩ := hcusp f i hi
        exact absurd (hPF.2 h3) hi
      · rw [show ((1 : S.Γ).1 q₀) = q₀ from rfl, dist_self]
        linarith [hR f]
  choose G hG hGR using hG
  have hnull : ∀ (f : I), ∀ i ∉ PF f, lorentz (Z f i) (Z f i) = 0 ∧
      Z f i ∈ closure futureCone ∧ Z f i ≠ 0 := fun f i hi => by
    obtain ⟨c, δ, hδ⟩ := (hcusp f i hi).2
    obtain ⟨h0, hcl, -, hne0⟩ := cuspVector_mem (C.g c)
    rw [hδ, lorentz_lorentzRep]
    exact ⟨h0, map_mem_closure (lorentzRep δ.1).continuous hcl
      fun v hv => lorentzRep_mem_futureCone δ.1 hv,
      fun h => hne0 ((lorentzRep δ.1).map_eq_zero_iff.1 h)⟩
  refine ⟨Fintype.card I, fun b => Z (e.symm b), fun b => PF (e.symm b), fun b => G (e.symm b),
    ?_, ⟨?_, ?_, ?_, ?_, fun v hv => ?_⟩, fun b i hi => (hcusp _ i hi).2, fun c => ?_,
    fun b γ hγ => ?_⟩
  · calc Fintype.card I ≤ Fintype.card (Fin 4 → Fin n) := Fintype.card_subtype_le _
      _ = n ^ 4 := by simp
      _ ≤ (n + 4) ^ 4 := Nat.pow_le_pow_left (Nat.le_add_right n 4) 4
  · exact fun b i hi => hl.mem_futureCone (e.symm b).2.1
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (hPF.1 hi)
  · intro b i hi
    obtain ⟨-, hcl, hne0⟩ := hnull _ i hi
    obtain ⟨c, δ, hδ⟩ := (hcusp _ i hi).2
    refine ⟨hcl, hne0, hG _ i hi, ?_⟩
    rw [hδ, show lorentzRep δ.1 = lorentzRep.comp S.Γ.subtype δ from rfl,
      (isLabelSpace_lorentz S q₀).labels_map]
    exact (exists_mem_labels_cuspVector C c q₀).2.1.smul_set
  · intro b i hi i' hi'
    rw [(hcusp _ i hi).1, (hcusp _ i' hi').1]
  · intro b i hi b' i' hi' g
    obtain ⟨h0, hcl, hne0⟩ := hnull _ i hi
    obtain ⟨h0', hcl', -⟩ := hnull _ i' hi'
    refine add_mem_futureCone_or_eq_smul h0 ?_ hcl (map_mem_closure (lorentzRep g.1).continuous
      hcl' fun w hw => lorentzRep_mem_futureCone g.1 hw) hne0
    exact (lorentz_lorentzRep g.1 _ _).trans h0'
  · -- the translates cover
    have hne' : ∀ p ∉ cuspRegion S C.g 1, relativeClass ({p}ᶜ : Set X) c₁ ≠ 0 :=
      fun p hp => hclass p (hcore p hp)
    rcases exists_coned_combination C le_rfl hφ c₁ hbd hne' hv with
      ⟨τ, hτ, γ, hγ, w, hw, hsum⟩ | ⟨i, τ, hτ, F, hF, hFτ, γ, hγ, w, β, hw, hβ, hsum⟩
    · obtain ⟨u, h, huT, rfl⟩ := hsupp τ hτ
      obtain ⟨s, hs, hd, hu⟩ := hvert _ huT
      obtain ⟨idx, F, hidx, -, hFp, hFv⟩ := hl.exists_sectionLift hjP hvtx hs hd u h hu
      obtain ⟨⟨ε, hε⟩, hεF⟩ := S.proj_isQuotientCoveringMap.exists_smul_eq_of_stdSimplex_lifts
        (F := F) (F' := simplexLift S (jP.comp (affineSimplexIn u h))) fun x =>
          (ContinuousMap.congr_fun (projMap_comp_simplexLift S _) x).trans
            (ContinuousMap.congr_fun hFp x).symm
      have hmem : ∀ l, idx l ∈ s := fun l => hidx ▸ Finset.mem_image_of_mem idx (Finset.mem_univ l)
      let f : I := ⟨idx, by rw [hidx]; exact hs, fun l _ => Finset.disjoint_left.1 hd (hmem l)⟩
      refine ⟨⟨γ, hγ⟩ * ⟨ε, hε⟩, e f, w, hw, ?_⟩
      rw [← hsum]
      show lorentzRep (γ * ε) _ = _
      rw [map_mul, e.symm_apply_apply]
      show lorentzRep γ (lorentzRep ε _) = _
      simp only [map_sum, map_smul, Z, f, hidx]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show simplexLift S (jP.comp (affineSimplexIn u h)) (stdSimplex.vertex l) =
          ε (F (stdSimplex.vertex l)) from hεF _, hφ ε hε, ← lorentzRep_toHyperboloid, hFv,
        hφv s hs hd _ (hmem l)]
    · obtain ⟨s, c, idx, δ, F₀, hd, hcs, hidx, hF₀, hF₀τ, hδ, hF₀v⟩ := hlift τ hτ
      obtain ⟨⟨ε, hε⟩, hεF⟩ := S.proj_isQuotientCoveringMap.exists_smul_eq_of_stdSimplex_lifts
        (F := F₀) (F' := F) fun x =>
          (ContinuousMap.congr_fun hFτ x).trans (ContinuousMap.congr_fun hF₀τ x).symm
      obtain ⟨rfl, him⟩ := C.eq_and_image_highPart hε le_rfl le_rfl (i := c) (j := i)
        ⟨F (stdSimplex.vertex 0),
          ⟨F₀ (stdSimplex.vertex 0), hF₀ (mem_range_self _), (hεF _).symm⟩,
          hF (mem_range_self _)⟩
      have hmem : ∀ l, idx l ∈ s := fun l => hidx ▸ Finset.mem_image_of_mem idx (Finset.mem_univ l)
      have him' : Finset.univ.image (Fin.snoc idx (a c) : Fin 4 → Fin n) = insert (a c) s := by
        rw [image_univ_snoc, hidx]
      let f : I := ⟨Fin.snoc idx (a c), by rw [him']; exact hcs, fun l hl3 => by
        obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.2 (show l ≠ Fin.last 3 from hl3)
        rw [Fin.snoc_castSucc]
        exact Finset.disjoint_left.1 hd (hmem l')⟩
      refine ⟨⟨γ, hγ⟩ * (⟨ε, hε⟩ * δ⁻¹), e f, Fin.snoc w β, fun l => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun l' => ?_) l
        · rwa [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]
          exact hw l'
      have hback : ∀ x, lorentzRep ((⟨ε, hε⟩ * δ⁻¹ : S.Γ).1) (lorentzRep δ.1 x) =
          lorentzRep ε x := fun x => by
        show (lorentzRep (ε * δ.1⁻¹) * lorentzRep δ.1) x = _
        rw [← map_mul, inv_mul_cancel_right]
      rw [← hsum]
      show lorentzRep (γ * (⟨ε, hε⟩ * δ⁻¹ : S.Γ).1) _ = _
      rw [map_mul, e.symm_apply_apply, Fin.sum_univ_castSucc]
      show lorentzRep γ (lorentzRep (⟨ε, hε⟩ * δ⁻¹ : S.Γ).1 _) = _
      simp only [map_sum, map_smul, map_add, Z, f, him', Fin.snoc_last, Fin.snoc_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) ?_
      · rw [← hF₀v, hback, show F (stdSimplex.vertex l) = ε (F₀ (stdSimplex.vertex l)) from hεF _,
          hφ ε hε, lorentzRep_toHyperboloid]
      · rw [hδ, hback, lorentzRep_cuspVector_eq_of_image_highPart him]
  · obtain ⟨s, hs, hd, hcs, hs3⟩ := hall c
    let idx : Fin 3 → Fin n := s.orderEmbOfFin hs3
    have him' : Finset.univ.image (Fin.snoc idx (a c) : Fin 4 → Fin n) = insert (a c) s := by
      rw [image_univ_snoc, Finset.image_orderEmbOfFin_univ]
    let f : I := ⟨Fin.snoc idx (a c), by rw [him']; exact hcs, fun l hl3 => by
      obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.2 (show l ≠ Fin.last 3 from hl3)
      rw [Fin.snoc_castSucc]
      exact Finset.disjoint_left.1 hd (Finset.orderEmbOfFin_mem s hs3 l')⟩
    obtain ⟨δ, hδ, -⟩ := hl.cusp _ hcs c (Finset.mem_insert_self _ _)
    refine ⟨e f, Fin.last 3, ?_, δ, ?_⟩ <;> simp only [e.symm_apply_apply]
    · rw [hPF, not_not]
      show (Fin.snoc idx (a c) : Fin 4 → Fin n) (Fin.last 3) ∈ A
      rw [Fin.snoc_last, hl.cone_eq]
      exact Finset.mem_image_of_mem a (Finset.mem_univ c)
    · simp only [Z, f, him', Fin.snoc_last, hδ]
  · simp only [nearElements, mem_insert_iff, mem_iUnion, mem_ofPred_eq] at hγ
    rcases hγ with rfl | ⟨i, hi, hle⟩
    · linarith [hGR (e.symm b), hR (e.symm b)]
    obtain ⟨ε, hε, hεR⟩ := hl.vertex _ (e.symm b).2.1 _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (hPF.1 hi)
    rw [show Z (e.symm b) i = toHyperboloid (ε.1 q₀) from hε, distanceForm_toHyperboloid,
      distanceForm_toHyperboloid, Real.cosh_le_cosh,
      abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hle
    linarith [dist_triangle (γ.1 q₀) (ε.1 q₀) q₀, hGR (e.symm b), dist_comm q₀ (ε.1 q₀),
      dist_triangle ((G (e.symm b)).1 q₀) q₀ (ε.1 q₀)]

end IsConedLift

end LowDimensionalTopology.Tower

end
