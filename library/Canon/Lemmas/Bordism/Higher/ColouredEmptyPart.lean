import Canon.Lemmas.Bordism.Higher.ColouredBoxImage
import Canon.Lemmas.Bordism.Higher.NonemptyFibre

/-!
# When a family of bordisms with coloured boundary is empty

A family of bordisms with coloured boundary that has a single interval in some direction is empty as
soon as one of its members is: its part over the intervals of the directions before that one is
empty, by induction, so the rest stays in a compact part of the boxes, and its image in the other
directions is open and closed.  Hence being empty is constant on path components.

## Main results

* `HigherBord.StableBdryTuple.eq_empty_of_spatial`: a family with an empty pullback is empty.
* `HigherBord.PBordStrBdryGamma.eq_empty_iff_of_π₀_mk_eq`: being empty is constant on path
  components.
-/

open Filter Topology Bundle

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {r n d m l l' : ℕ} {k k' : Fin d → ℕ}

/-- The first coordinate in `ℝ^∞` of a point of the ambient space. -/
noncomputable def Ambient.height (r d l : ℕ) : Ambient r d l →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun e := extendZero r e.1 0
      map_add' e e' := by
        unfold extendZero
        split_ifs <;> simp
      map_smul' a e := by
        unfold extendZero
        split_ifs <;> simp }

/-- The part over the closed half-space of `ℝ^∞`. -/
def Total.halfSpace (r d l : ℕ) : Set (Total r d l) := {x | 0 ≤ Ambient.height r d l x.toAmbient}

/-- The part over the closed half-space is closed. -/
theorem Total.isClosed_halfSpace : IsClosed (Total.halfSpace r d l) :=
  isClosed_le continuous_const ((Ambient.height r d l).continuous.comp Total.continuous_toAmbient)

/-- Let a family of structured bordisms cross the hyperplane of `ℝ^∞` transversally.  Near a point
over an interval of the direction `i` its part over the closed half-space projects onto a
neighbourhood in the box coordinates `i, …, d` and the simplex. -/
theorem StrSimplex.image_upperCoords_halfSpace_mem_nhds (σ : StrSimplex F E r n d k l)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) (i : Fin d) (j : Fin (k i + 1))
    {x : Total r d l} (hx : x ∈ σ.M ∩ Total.halfSpace r d l) (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i)
    (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) :
    (fun x : Total r d l => upperCoords i x.2) '' (σ.M ∩ Total.halfSpace r d l) ∈
      𝓝 (upperCoords i x.2) := by
  obtain ⟨hx, hx0⟩ := hx
  rcases (show 0 ≤ Ambient.height r d l x.toAmbient from hx0).lt_or_eq with hpos | hzero
  · refine Filter.mem_of_superset (σ.toPBordSimplex.setOf_exists_upperCoords_eq_mem_nhds i j hx h1 h2
      ((isOpen_lt continuous_const (Ambient.height r d l).continuous).mem_nhds hpos)
      (0 : Ambient r d l →L[ℝ] Fin 0 → ℝ) fun t => ⟨0, Submodule.zero_mem _, fun _ _ => rfl,
        Subsingleton.elim _ _⟩) ?_
    rintro _ ⟨y, hy, hy0, -, rfl⟩
    exact ⟨y, ⟨hy, (le_of_lt hy0 : 0 ≤ Ambient.height r d l y.toAmbient)⟩, rfl⟩
  · obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
    have hz1 : z.1.1.2 = x.2 := congrArg Prod.snd hzx
    obtain ⟨z', ⟨q, rfl⟩, hz'x, hz'v, hz'0⟩ := htr.2 i j z hz
      ((congrArg (fun y : TotalInf d l => y.1 0) hzx).trans hzero.symm) (hz1 ▸ h1) (hz1 ▸ h2)
    obtain rfl : q.1.1 = x := Total.toInf_injective (hz'x.trans hzx)
    have hv : Ambient.height r d l (q.1.2.1, q.1.2.2, 0) ≠ 0 := hz'v
    refine Filter.mem_of_superset (σ.toPBordSimplex.setOf_exists_upperCoords_eq_mem_nhds i j hx h1 h2
      Filter.univ_mem (Ambient.height r d l) fun t =>
        ⟨(t / Ambient.height r d l (q.1.2.1, q.1.2.2, 0)) • q.1.2, Submodule.smul_mem _ _ q.2.2,
          fun i' hi' => ?_, ?_⟩) ?_
    · exact (congrArg (_ * ·) (hz'0 i' hi')).trans (mul_zero _)
    · exact (congrArg (fun w => Ambient.height r d l (_ • q.1.2.1, _ • q.1.2.2, w))
        (smul_zero _).symm).trans ((map_smul (Ambient.height r d l) _
          (q.1.2.1, q.1.2.2, 0)).trans (div_mul_cancel₀ t hv))
    · rintro _ ⟨y, hy, -, hy0, rfl⟩
      exact ⟨y, ⟨hy, ((hzero.trans hy0.symm).le : 0 ≤ Ambient.height r d l y.toAmbient)⟩, rfl⟩

/-- Let a family of structured bordisms cross the hyperplane of `ℝ^∞` transversally and have a
single interval in the direction `i`.  If its part over the closed half-space avoids the first and
the last interval of the directions before `i`, it is empty or lies over every point of the box
coordinates `i, …, d` and the simplex. -/
theorem StrSimplex.exists_mem_halfSpace_of_nonempty (σ : StrSimplex F E r n d k l)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) {i : Fin d} (hk : k i = 0)
    (hout : ∀ x ∈ σ.M ∩ Total.halfSpace r d l, ∀ i' < i,
      (σ.I i').b 0 x.2.2 ≤ x.2.1 i' ∧ x.2.1 i' ≤ (σ.I i').a (Fin.last (k i')) x.2.2)
    (hne : (σ.M ∩ Total.halfSpace r d l).Nonempty) {p : (Fin d → ℝ) × ExtSimplex l}
    (hp : p ∈ boxFamily σ.I) :
    ∃ x ∈ σ.M ∩ Total.halfSpace r d l, upperCoords i x.2 = upperCoords i p := by
  by_contra hq
  let S := (fun x : Total r d l => upperCoords i x.2) '' (σ.M ∩ Total.halfSpace r d l)
  have hclosed : ∀ q ∈ closure S, q ∈ upperCoords i '' boxFamily σ.I → q ∈ S := fun q h h' =>
    σ.toPBordSimplex.mem_image_upperCoords_inter_of_mem_closure i Total.isClosed_halfSpace hout h h'
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hb := σ.subset_box x hx.1 i
    rw [show Fin.last (k i) = 0 from Fin.ext (by simp [hk])] at hb
    exact σ.image_upperCoords_halfSpace_mem_nhds htr i 0 hx hb.1.le hb.2.le
  obtain ⟨x, hx⟩ := hne
  obtain ⟨q, -, hq1, hq2⟩ := ((isPreconnected_boxFamily σ.I).image _
    (continuous_upperCoords i).continuousOn) S (closure S)ᶜ hopen isClosed_closure.isOpen_compl
    (fun q hq => or_iff_not_imp_left.2 fun h => fun h' => h (hclosed q h' hq))
    ⟨upperCoords i x.2, ⟨x.2, σ.subset_box x hx.1, rfl⟩, x, hx, rfl⟩
    ⟨upperCoords i p, ⟨p, hp, rfl⟩, fun h => hq (hclosed _ h ⟨p, hp, rfl⟩)⟩
  exact hq2 (subset_closure hq1)

namespace StableBdryTuple

/-- With a single interval in one direction, an entry of a family of tuples of bordisms with
coloured boundary is empty as soon as a pullback of it is. -/
theorem eq_empty_of_spatial (i : Fin d) : ∀ {k : Fin d → ℕ}, k i = 0 →
    ∀ (p : StableBdryTuple F E n d m k l) (β : Fin m) (f : Fin (l' + 1) → Fin (l + 1)),
      (p.spatial f).1.2 β = ∅ → p.1.2 β = ∅ := by
  induction i using WellFounded.induction (wellFounded_lt (α := Fin d)) with
  | _ i ih =>
    intro k hk p β f h
    obtain ⟨q, hI, htr, hG⟩ := p.2
    obtain ⟨r, hr⟩ := q.2.1
    obtain ⟨σ, hσI, hσG⟩ := hr β
    rw [hI] at hσI
    have hmem : ∀ x ∈ σ.M ∩ Total.halfSpace r d l, ∃ z ∈ p.1.2 β, z.1.1 = x.toInf := by
      intro x hx
      obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx.1
      refine ⟨z, ?_, hzx⟩
      rw [hG, ← hσG]
      exact ⟨hz, hx.2.trans_eq (congrArg (fun y : TotalInf d l => y.1 0) hzx).symm⟩
    -- no point lies over an interval of a direction before `i`
    have hout : ∀ z ∈ p.1.2 β, ∀ i' < i, ∀ j, ¬((p.1.1 i').a j z.1.1.2.2 < z.1.1.2.1 i' ∧
        z.1.1.2.1 i' < (p.1.1 i').b j z.1.1.2.2) := by
      intro z hz i' hi' j hj
      have hg : ∀ a : Fin d, ∃ (ka : ℕ) (g : Fin (ka + 1) →o Fin (k a + 1)),
          (a = i' → ka = 0 ∧ ∀ z, (g z : ℕ) = j) ∧
          (a ≠ i' → g 0 = 0 ∧ g (Fin.last ka) = Fin.last _) := by
        intro a
        by_cases ha : a = i'
        · subst ha
          exact ⟨0, ⟨fun _ => j, fun _ _ _ => le_rfl⟩, fun _ => ⟨rfl, fun _ => rfl⟩,
            fun h => absurd rfl h⟩
        · exact ⟨_, OrderHom.id, fun h => absurd h ha, fun _ => ⟨rfl, rfl⟩⟩
      choose ka g hgi hga using hg
      have hgj : ∀ z, g i' z = j := fun z => Fin.ext ((hgi i' rfl).2 z)
      have h' : (p.reindex g).1.2 β = ∅ := ih i' hi' (hgi i' rfl).1 (p.reindex g) β f
        (Set.subset_eq_empty (fun z hz => hz.1) h)
      refine h'.subset (show z ∈ (p.reindex g).1.2 β from ⟨hz, fun a => ?_⟩)
      by_cases ha : a = i'
      · subst ha
        change (p.1.1 a).a (g a 0) _ < _ ∧ _ < (p.1.1 a).b (g a (Fin.last _)) _
        rw [hgj, hgj]
        exact hj
      · obtain ⟨h0, h1⟩ := hga a ha
        change (p.1.1 a).a (g a 0) _ < _ ∧ _ < (p.1.1 a).b (g a (Fin.last _)) _
        rw [h0, h1]
        exact p.subset_box β hz a
    by_contra hne
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
    let s : ExtSimplex l := ExtSimplex.map f (ExtSimplex.vertex 0)
    have hp : ((fun i => ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2, s) :
        (Fin d → ℝ) × ExtSimplex l) ∈ boxFamily σ.I := fun i => by
      have hab : (σ.I i).a 0 s < (σ.I i).b (Fin.last (k i)) s :=
        ((σ.I i).lt 0 s).trans_le ((σ.I i).b_mono 0 _ (Fin.zero_le _) s)
      change (σ.I i).a 0 s < ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2 ∧
        ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2 < (σ.I i).b (Fin.last (k i)) s
      constructor <;> linarith
    have hne' : (σ.M ∩ Total.halfSpace r d l).Nonempty := by
      rw [hG, ← hσG] at hz
      obtain ⟨⟨x, rfl⟩, hx⟩ := hz
      exact ⟨x.1.1, x.2.1, hx⟩
    have hout' : ∀ x ∈ σ.M ∩ Total.halfSpace r d l, ∀ i' < i,
        (σ.I i').b 0 x.2.2 ≤ x.2.1 i' ∧ x.2.1 i' ≤ (σ.I i').a (Fin.last (k i')) x.2.2 := by
      intro x hx i' hi'
      obtain ⟨w, hw, hwx⟩ := hmem x hx
      have hwx2 : w.1.1.2 = x.2 := congrArg (fun y : TotalInf d l => y.2) hwx
      have hb := p.subset_box β hw i'
      have ho := hout w hw i' hi'
      rw [hwx2] at hb ho
      rw [hσI]
      exact ⟨not_lt.1 fun h => ho 0 ⟨hb.1, h⟩, not_lt.1 fun h => ho (Fin.last _) ⟨h, hb.2⟩⟩
    obtain ⟨x, hx, hxs⟩ := σ.exists_mem_halfSpace_of_nonempty (by rw [hσI, hσG]; exact htr β) hk
      hout' hne' hp
    obtain ⟨w, hw, hwx⟩ := hmem x hx
    have hw2 : w.1.1.2.2 = s := (congrArg (fun y : TotalInf d l => y.2.2) hwx).trans
      (congrArg (fun y => y.2) hxs)
    have hmap : GraphInf.map f (((w.1.1.1, w.1.1.2.1, ExtSimplex.vertex 0), w.1.2), w.2) = w :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hw2.symm)) rfl) rfl
    exact h.subset (show (((w.1.1.1, w.1.1.2.1, ExtSimplex.vertex 0), w.1.2), w.2) ∈
      GraphInf.map f ⁻¹' p.1.2 β from (congrArg (· ∈ p.1.2 β) hmap).mpr hw)

/-- With a single interval in one direction, an entry of a family of tuples of bordisms with
coloured boundary is empty exactly when a pullback of it is. -/
theorem spatial_eq_empty_iff {i : Fin d} (hk : k i = 0) (p : StableBdryTuple F E n d m k l)
    (β : Fin m) (f : Fin (l' + 1) → Fin (l + 1)) : (p.spatial f).1.2 β = ∅ ↔ p.1.2 β = ∅ :=
  ⟨p.eq_empty_of_spatial i hk β f, fun h => (congrArg (GraphInf.map f ⁻¹' ·) h).trans rfl⟩

end StableBdryTuple

open CategoryTheory Opposite Simplicial HigherCat in
/-- Being empty is constant on the path components of the bordisms with coloured boundary with a
single interval in one direction. -/
theorem PBordStrBdryGamma.eq_empty_iff_of_π₀_mk_eq {m : SegalGamma} {K : Fin d → SimplexCategory}
    {i : Fin d} (hK : (K i).len = 0) {p q : (((PBordStrBdryGamma F E n d).obj m).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) (β : Fin m) : p.1.2 β = ∅ ↔ q.1.2 β = ∅ := by
  induction (SSet.π₀.mk_eq_mk_iff _ _).1 h with
  | rel u u' e =>
    obtain ⟨e⟩ := e
    have h0 : (((PBordStrBdryGamma F E n d).obj m).obj (op K)).map (SimplexCategory.δ 1).op e.edge =
      u := e.src_eq
    have h1 : (((PBordStrBdryGamma F E n d).obj m).obj (op K)).map (SimplexCategory.δ 0).op e.edge =
      u' := e.tgt_eq
    exact ((iff_of_eq (congrArg (fun x => x.1.2 β = ∅) h0)).symm.trans
      ((StableBdryTuple.spatial_eq_empty_iff hK e.edge β _).trans
        (StableBdryTuple.spatial_eq_empty_iff hK e.edge β _).symm)).trans
          (iff_of_eq (congrArg (fun x => x.1.2 β = ∅) h1))
  | refl u => exact Iff.rfl
  | symm u u' _ ih => exact (ih h.symm).symm
  | trans u u' u'' h1 h2 ih1 ih2 =>
    exact (ih1 ((SSet.π₀.mk_eq_mk_iff _ _).2 h1)).trans (ih2 ((SSet.π₀.mk_eq_mk_iff _ _).2 h2))

end HigherBord
