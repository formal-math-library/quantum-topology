import Canon.CobordismLurie.FibrewiseSimplex
import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Structured
import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Families
import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Saddle
import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Trivial
import Canon.Bordism.Higher.PBordSimplex.Sanity
import Canon.Bordism.Higher.StrSimplex.Sanity
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Tests for fibrewise bounded families of bordisms

The families that are bounded over the whole extended simplex are fibrewise bounded and are
exactly those among the fibrewise bounded ones with bounded image in `V`; over a point, the
vertices, the two notions agree, and the member of a family over a vertex is such a vertex.
Every fibrewise bounded family is a trivial family (clause (2b) of Definition 5.6): any two
members are diffeomorphic, outside the standard simplex as over it.  The condition is not that
the family be constant outside the standard simplex, which pullback along a degeneracy destroys.
Examples: boxes sliding along `V = ℝ` with the parameter, framed by their coordinates, which
have no common bound; the cup, cut outside its turning point only, and cups moving along `V`;
curves each of whose members is bounded while those over the standard simplex have no common
bound.  Non-examples: curves of which the member over the midpoint of the
simplex runs off to infinity while those over the vertices are bounded; curves of which only a
member outside the standard simplex does; hyperbolas that degenerate to crossing lines over a
point outside the standard simplex; a closed family of single points that is not proper;
a manifold outside the boxes, also one over points outside the standard simplex only; points
where the manifold is to be cut, also moving ones.  The map of a structure to `X` cannot jump
from member to member.
-/

namespace CobordismLurie.FibrewiseSimplexSanity

open HigherBord Bundle FamilyExamples
open scoped ContDiff

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- A family bounded over the whole extended simplex is fibrewise bounded, with the same
intervals and manifold. -/
theorem exists_of_pbord (σ : PBordSimplex r n d k l) :
    ∃ τ : FibPBordSimplex r n d k l, τ.I = σ.I ∧ τ.M = σ.M :=
  ⟨{ I := σ.I
     M := σ.M
     subset_box := σ.subset_box
     isBounded_fibre := fun _ =>
       σ.isBounded.subset (Set.image_mono fun _ h => h.1)
     isClosed := σ.isClosed
     proper := σ.proper
     submersion := σ.submersion
     cut_submersive := σ.cut_submersive }, rfl, rfl⟩

/-- The library's notion back: a fibrewise bounded family is a family of the library exactly when
its image in `V` is bounded. -/
theorem exists_pbord_iff (σ : FibPBordSimplex r n d k l) :
    (∃ τ : PBordSimplex r n d k l, τ.I = σ.I ∧ τ.M = σ.M) ↔
      Bornology.IsBounded (Prod.fst '' σ.M) := by
  refine ⟨fun ⟨τ, _, hM⟩ => hM ▸ τ.isBounded, fun h => ⟨?_, ?_, ?_⟩⟩
  · exact
      { I := σ.I
        M := σ.M
        subset_box := σ.subset_box
        isBounded := h
        isClosed := σ.isClosed
        proper := σ.proper
        submersion := σ.submersion
        cut_submersive := σ.cut_submersive }
  · rfl
  · rfl

/-- Over a point the two readings of boundedness agree: a `0`-simplex is a bordism of the
library, bounded in `V`. -/
theorem exists_pbord_zero (σ : FibPBordSimplex r n d k 0) :
    ∃ τ : PBordSimplex r n d k 0, τ.I = σ.I ∧ τ.M = σ.M := by
  refine (exists_pbord_iff σ).2 ((σ.isBounded_fibre (ExtSimplex.vertex 0)).subset ?_)
  rintro v ⟨x, hx, rfl⟩
  exact ⟨x, ⟨hx, Subsingleton.elim _ _⟩, rfl⟩

/-- Clause (2b) of Definition 5.6 of the source, read as for the families of the library, is no
further condition: every fibrewise bounded family is diffeomorphic, over the extended simplex, to
the product of its member at any point `s₀` with the extended simplex. -/
theorem isTrivialFamily (σ : FibPBordSimplex r n d k l) (s₀ : ExtSimplex l) :
    ∃ Θ Ψ : Ambient r d l → Ambient r d l,
      let P : Set (Ambient r d l) :=
        Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r d l) ∈ σ.M}
      Set.MapsTo Θ (Total.toAmbient '' σ.M) P ∧ Set.MapsTo Ψ P (Total.toAmbient '' σ.M) ∧
        Set.InvOn Ψ Θ (Total.toAmbient '' σ.M) P ∧
        (∀ e ∈ Total.toAmbient '' σ.M, ContDiffAt ℝ ∞ Θ e ∧ (Θ e).2.2 = e.2.2) ∧
        ∀ e ∈ P, ContDiffAt ℝ ∞ Ψ e ∧ (Ψ e).2.2 = e.2.2 :=
  σ.exists_trivialization s₀

/-- No member differs in its diffeomorphism type, in particular none over a point outside the
standard simplex: the members over any two points of the extended simplex are diffeomorphic. -/
theorem exists_diffeomorphism_members (σ : FibPBordSimplex r n d k l) (s s' : ExtSimplex l) :
    ∃ f g : (Fin r → ℝ) × (Fin d → ℝ) → (Fin r → ℝ) × (Fin d → ℝ),
      let A : Set ((Fin r → ℝ) × (Fin d → ℝ)) := {p | (p.1, p.2, s) ∈ σ.M}
      let B : Set ((Fin r → ℝ) × (Fin d → ℝ)) := {p | (p.1, p.2, s') ∈ σ.M}
      Set.MapsTo f A B ∧ Set.MapsTo g B A ∧ Set.InvOn g f A B ∧
        (∀ p ∈ A, ContDiffAt ℝ ∞ f p) ∧ ∀ p ∈ B, ContDiffAt ℝ ∞ g p := by
  obtain ⟨Θ, Ψ, hΘ, hΨ, ⟨hl, hr⟩, hΘs, hΨs⟩ := σ.exists_trivialization s'
  let ι : (Fin r → ℝ) × (Fin d → ℝ) → Ambient r d l := fun p => (p.1, p.2, s.1)
  let pr : Ambient r d l → (Fin r → ℝ) × (Fin d → ℝ) := fun e => (e.1, e.2.1)
  have hι : ContDiff ℝ ∞ ι := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hpr : ContDiff ℝ ∞ pr := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hA : ∀ p : (Fin r → ℝ) × (Fin d → ℝ), (p.1, p.2, s) ∈ σ.M →
      ι p ∈ Total.toAmbient '' σ.M := fun p hp => ⟨_, hp, rfl⟩
  have hB : ∀ p : (Fin r → ℝ) × (Fin d → ℝ), (p.1, p.2, s') ∈ σ.M →
      ι p ∈ Total.toAmbient '' {y | ((y.1, y.2.1, s') : Total r d l) ∈ σ.M} :=
    fun p hp => ⟨(p.1, p.2, s), hp, rfl⟩
  have hιpr : ∀ e : Ambient r d l, e.2.2 = s.1 → ι (pr e) = e :=
    fun e he => Prod.ext rfl (Prod.ext rfl he.symm)
  refine ⟨pr ∘ Θ ∘ ι, pr ∘ Ψ ∘ ι, fun p hp => ?_, fun p hp => ?_,
    ⟨fun p hp => ?_, fun p hp => ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨y, hy, hye⟩ := hΘ (hA p hp)
    show ((Θ (ι p)).1, (Θ (ι p)).2.1, s') ∈ σ.M
    rw [← hye]
    exact hy
  · obtain ⟨y, hy, hye⟩ := hΨ (hB p hp)
    have h3 : y.2.2 = s := Subtype.ext
      ((congrArg (fun e : Ambient r d l => e.2.2) hye).trans (hΨs _ (hB p hp)).2)
    show ((Ψ (ι p)).1, (Ψ (ι p)).2.1, s) ∈ σ.M
    rw [← hye, ← h3]
    exact hy
  · show pr (Ψ (ι (pr (Θ (ι p))))) = p
    rw [hιpr _ (hΘs _ (hA p hp)).2, hl (hA p hp)]
  · show pr (Θ (ι (pr (Ψ (ι p))))) = p
    rw [hιpr _ (hΨs _ (hB p hp)).2, hr (hB p hp)]
  · exact hpr.contDiffAt.comp p ((hΘs _ (hA p hp)).1.comp p hι.contDiffAt)
  · exact hpr.contDiffAt.comp p ((hΨs _ (hB p hp)).1.comp p hι.contDiffAt)

/-- The hyperbolas `v² - t² = s₁ - 2`, whose member over `(-1, 2)`, outside the standard simplex,
is a pair of crossing lines, form no fibrewise bounded family, whatever the intervals. -/
theorem not_exists_saddle {k : Fin 1 → ℕ} :
    ¬ ∃ σ : FibPBordSimplex 1 1 1 k 1, σ.M = saddle :=
  fun ⟨σ, hM⟩ => not_submersion_saddle (hM ▸ σ.submersion saddlePoint (hM ▸ saddlePoint_mem))

/-- With intervals clear of the turning points the hyperbolas satisfy every condition on a
fibrewise bounded family other than submersion onto the extended simplex, and that one at every
point but the crossing; the crossing lies outside the standard simplex. -/
theorem saddle_other_clauses :
    (∀ x ∈ saddle, x.2 ∈ boxFamily saddleBox) ∧
      (∀ s : ExtSimplex 1,
        Bornology.IsBounded (Prod.fst '' {x : Total 1 1 1 | x ∈ saddle ∧ x.2.2 = s})) ∧
      (∀ x ∈ closure saddle, x.2 ∈ boxFamily saddleBox → x ∈ saddle) ∧
      (∀ K : Set ((Fin 1 → ℝ) × ExtSimplex 1), K ⊆ boxFamily saddleBox → IsCompact K →
        IsCompact (saddle ∩ Prod.snd ⁻¹' K)) ∧
      (∀ x ∈ saddle, x ≠ saddlePoint → IsSubmersiveOnAt (1 + 1) (Total.toAmbient '' saddle)
        (simplexProj 1 1 1) (simplexDirection 1) x.toAmbient) ∧
      (∀ i j, ∀ x ∈ saddle, (saddleBox i).a j x.2.2 ≤ x.2.1 i →
        x.2.1 i ≤ (saddleBox i).b j x.2.2 → IsSubmersiveOnAt (1 + 1) (Total.toAmbient '' saddle)
          (cutProj 1 1 1 i) (Submodule.prod ⊤ (simplexDirection 1)) x.toAmbient) ∧
      saddlePoint.2.2.1 0 < 0 :=
  ⟨fun _ hx => hx.1, saddle_isBounded_fibre, saddle_isClosed, saddle_proper,
    fun _ hx hne => saddle_submersion hx hne,
    fun i j _ hx h1 h2 => saddle_cut_submersive i j hx h1 h2, by simp [saddlePoint]⟩

/-- Clause (2b) cannot ask that a family be constant outside the standard simplex: such a family
pulls back along a degeneracy, as the simplicial structure requires, to one that varies along a
segment outside the standard `2`-simplex. -/
theorem exists_constant_outside_with_varying_pullback :
    ∃ (σ : FibPBordSimplex 1 1 1 (fun _ => 0) 1) (τ : FibPBordSimplex 1 1 1 (fun _ => 0) 2),
      τ.M = Total.map (![0, 1, 1] : Fin 3 → Fin 2) ⁻¹' σ.M ∧
      (∀ i : Fin 2, ∀ v t, ∀ s : ExtSimplex 1, s.1 i ≤ 0 →
        ((((v, t, s) : Total 1 1 1) ∈ σ.M) ↔
          ((v, t, ExtSimplex.vertex i.rev) : Total 1 1 1) ∈ σ.M)) ∧
      ∃ (v : Fin 1 → ℝ) (t : Fin 1 → ℝ) (s s' : ExtSimplex 2), s.1 2 < 0 ∧ s'.1 2 < 0 ∧
        ((v, t, s) : Total 1 1 2) ∈ τ.M ∧ ((v, t, s') : Total 1 1 2) ∉ τ.M := by
  let g : (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ) → ℝ := fun q => Real.smoothTransition (q.2 1)
  have hg : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)
  let σ : FibPBordSimplex 1 1 1 (fun _ => 0) 1 :=
    { I := unitBox
      M := levelFamily unitBox (fun _ => 1) g
      subset_box := fun _ hx => hx.1
      isBounded_fibre := fun s => by
        refine (Set.finite_singleton (fun _ : Fin 1 => g (0, s.1))).isBounded.subset ?_
        rintro v ⟨x, ⟨hx, rfl⟩, rfl⟩
        exact funext fun i => by rw [Fin.fin_one_eq_zero i]; simpa using hx.2
      isClosed := levelFamily_isClosed contDiff_const hg
      proper := levelFamily_proper contDiff_const hg (fun _ _ => one_ne_zero)
      submersion := fun _ hx =>
        levelFamily_submersion contDiff_const hg (fun _ _ => one_ne_zero) hx
      cut_submersive := fun i _ _ hx _ _ =>
        levelFamily_cut_submersive contDiff_const hg (fun _ _ => one_ne_zero) i hx }
  let f : Fin 3 → Fin 2 := ![0, 1, 1]
  refine ⟨σ,
    { I := fun i => (σ.I i).spatial f
      M := Total.map f ⁻¹' σ.M
      subset_box := fun x hx => σ.subset_box (Total.map f x) hx
      isBounded_fibre := σ.spatial_isBounded_fibre f
      isClosed := fun x hx hbox => σ.spatial_isClosed f x hx hbox
      proper := fun K hK hKc => σ.spatial_proper f K hK hKc
      submersion := fun x hx => submersion_preimage_map σ.submersion f x hx
      cut_submersive := fun i a x hx h1 h2 =>
        cut_preimage_map f i x (σ.cut_submersive i a _ hx h1 h2) }, rfl,
    fun i v t s hs => ?_, ?_⟩
  · have hg' : g (t, s.1) = g (t, (ExtSimplex.vertex i.rev : ExtSimplex 1).1) := by
      have h := s.2
      rw [Fin.sum_univ_two] at h
      fin_cases i
      · show Real.smoothTransition _ = Real.smoothTransition _
        simp at hs
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        simp [ExtSimplex.vertex, Fin.rev]
      · show Real.smoothTransition _ = Real.smoothTransition _
        simp at hs
        rw [Real.smoothTransition.zero_of_nonpos hs]
        simp [ExtSimplex.vertex, Fin.rev]
    show (_ ∧ _ = _) ↔ (_ ∧ _ = _)
    rw [hg']
    rfl
  · refine ⟨fun _ => 1, fun _ => 1 / 2,
      ⟨![0, 2, -1], by rw [Fin.sum_univ_three]; simp; norm_num⟩,
      ⟨![1 / 2, 1, -(1 / 2)], by rw [Fin.sum_univ_three]; simp⟩, by simp, by simp, ?_, ?_⟩
    · refine ⟨fun i => ?_, ?_⟩
      · show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
        norm_num
      · simp [Total.map, ExtSimplex.map, ExtSimplex.pushforward_apply, f, g, Finset.sum_filter,
          Fin.sum_univ_three, show (2 : ℝ) + -1 = 1 by norm_num]
    · rintro ⟨-, h⟩
      simp [Total.map, ExtSimplex.map, ExtSimplex.pushforward_apply, f, g, Finset.sum_filter,
        Fin.sum_univ_three] at h
      exact (Real.smoothTransition.lt_one_of_lt_one (by norm_num)).ne h.symm

/-- The member over a vertex is a bordism of the library, with the intervals at the vertex. -/
theorem exists_member (σ : FibPBordSimplex r n d k l) (j : Fin (l + 1)) :
    ∃ τ : PBordSimplex r n d k 0, (τ.I = fun i => (σ.I i).spatial fun _ : Fin 1 => j) ∧
      ∀ x : Total r d 0, x ∈ τ.M ↔ (x.1, x.2.1, ExtSimplex.vertex j) ∈ σ.M := by
  let ρ : FibPBordSimplex r n d k 0 :=
    { I := fun i => (σ.I i).spatial fun _ : Fin 1 => j
      M := Total.map (fun _ : Fin 1 => j) ⁻¹' σ.M
      subset_box := fun x hx => σ.subset_box (Total.map (fun _ : Fin 1 => j) x) hx
      isBounded_fibre := σ.spatial_isBounded_fibre _
      isClosed := fun x hx hbox => σ.spatial_isClosed _ x hx hbox
      proper := fun K hK hKc => σ.spatial_proper _ K hK hKc
      submersion := fun x hx => submersion_preimage_map σ.submersion _ x hx
      cut_submersive := fun i a x hx h1 h2 =>
        cut_preimage_map _ i x (σ.cut_submersive i a _ hx h1 h2) }
  obtain ⟨τ, hI, hM⟩ := exists_pbord_zero ρ
  refine ⟨τ, hI, fun x => ?_⟩
  rw [hM]
  change Total.map (fun _ : Fin 1 => j) x ∈ σ.M ↔ _
  have hx : Total.map (fun _ : Fin 1 => j) x = (x.1, x.2.1, ExtSimplex.vertex j) := by
    unfold Total.map
    rw [Subsingleton.elim x.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
  rw [hx]

/-- Boxes at the height `s_0 + c` of `ℝ` over the point `s` form a fibrewise bounded family. -/
theorem exists_slide (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ) :
    ∃ σ : FibPBordSimplex 1 d d k l, σ.I = I ∧ σ.M = slide I c :=
  ⟨{ I := I
     M := slide I c
     subset_box := fun _ hx => hx.1
     isBounded_fibre := slide_isBounded_fibre I c
     isClosed := slide_isClosed I c
     proper := slide_proper I c
     submersion := fun _ hx => slide_submersion I c hx
     cut_submersive := fun i _ _ hx _ _ => slide_cut_submersive I c i hx }, rfl, rfl⟩

/-- The sliding boxes are no family of the library. -/
theorem not_exists_pbord_slide (I : ∀ i : Fin d, IntSimplex (k i) 1) (c : ℝ) :
    ¬ ∃ τ : PBordSimplex 1 d d k 1, τ.M = slide I c :=
  fun ⟨τ, hM⟩ => not_isBounded_slide I c (hM ▸ τ.isBounded)

/-- Curves whose member over the midpoint of the simplex is unbounded form no fibrewise bounded
family, although their members over the vertices are bounded. -/
theorem not_exists_pole :
    ¬ ∃ σ : FibPBordSimplex 1 1 1 (fun _ => 0) 1, σ.M = pole :=
  fun ⟨σ, hM⟩ => not_isBounded_pole_fibre (hM ▸ σ.isBounded_fibre)

/-- The curves are closed, proper and submersed onto the simplex, and their members over the two
vertices are bounded. -/
theorem pole_other_clauses :
    (∀ x ∈ closure pole, x.2 ∈ boxFamily unitBox → x ∈ pole) ∧
      (∀ K : Set ((Fin 1 → ℝ) × ExtSimplex 1), K ⊆ boxFamily unitBox → IsCompact K →
        IsCompact (pole ∩ Prod.snd ⁻¹' K)) ∧
      (∀ x ∈ pole, IsSubmersiveOnAt (1 + 1) (Total.toAmbient '' pole) (simplexProj 1 1 1)
        (simplexDirection 1) x.toAmbient) ∧
      ∀ i, Bornology.IsBounded
        (Prod.fst '' {x : Total 1 1 1 | x ∈ pole ∧ x.2.2 = ExtSimplex.vertex i}) :=
  ⟨levelFamily_isClosed contDiff_poleDenominator contDiff_poleHeight,
    levelFamily_proper contDiff_poleDenominator contDiff_poleHeight poleDenominator_ne_zero,
    fun _ hx => levelFamily_submersion contDiff_poleDenominator contDiff_poleHeight
      poleDenominator_ne_zero hx, pole_isBounded_vertex⟩

/-- Curves with bounded members over the whole standard simplex and an unbounded one outside it
form no fibrewise bounded family. -/
theorem not_exists_outerPole :
    ¬ ∃ σ : FibPBordSimplex 1 1 1 (fun _ => 0) 1, σ.M = outerPole :=
  fun ⟨σ, hM⟩ => not_isBounded_outerPole_fibre (hM ▸ σ.isBounded_fibre)

/-- These curves are closed, proper and submersed onto the simplex, and every member over the
standard simplex is bounded. -/
theorem outerPole_other_clauses :
    (∀ x ∈ closure outerPole, x.2 ∈ boxFamily unitBox → x ∈ outerPole) ∧
      (∀ K : Set ((Fin 1 → ℝ) × ExtSimplex 1), K ⊆ boxFamily unitBox → IsCompact K →
        IsCompact (outerPole ∩ Prod.snd ⁻¹' K)) ∧
      (∀ x ∈ outerPole, IsSubmersiveOnAt (1 + 1) (Total.toAmbient '' outerPole) (simplexProj 1 1 1)
        (simplexDirection 1) x.toAmbient) ∧
      ∀ s : ExtSimplex 1, (∀ i, 0 ≤ s.1 i) →
        Bornology.IsBounded (Prod.fst '' {x : Total 1 1 1 | x ∈ outerPole ∧ x.2.2 = s}) :=
  ⟨levelFamily_isClosed contDiff_poleDenominator contDiff_outerPoleHeight,
    levelFamily_proper contDiff_poleDenominator contDiff_outerPoleHeight poleDenominator_ne_zero,
    fun _ hx => levelFamily_submersion contDiff_poleDenominator contDiff_outerPoleHeight
      poleDenominator_ne_zero hx, outerPole_isBounded_standard⟩

/-- The bound need not be uniform over compact pieces of the extended simplex: the spike is a
fibrewise bounded family whose members over the standard simplex have no common bound. -/
theorem exists_spike :
    ∃ σ : FibPBordSimplex 1 1 1 (fun _ => 0) 1, σ.I = unitBox ∧ σ.M = spike ∧
      ¬ Bornology.IsBounded
        (Prod.fst '' {x : Total 1 1 1 | x ∈ σ.M ∧ ∀ i, 0 ≤ x.2.2.1 i}) :=
  ⟨{ I := unitBox
     M := spike
     subset_box := fun _ hx => hx.1
     isBounded_fibre := spike_isBounded_fibre
     isClosed := levelFamily_isClosed contDiff_spikeDenominator contDiff_spikeHeight
     proper := levelFamily_proper contDiff_spikeDenominator contDiff_spikeHeight
       spikeDenominator_ne_zero
     submersion := fun _ hx => levelFamily_submersion contDiff_spikeDenominator
       contDiff_spikeHeight spikeDenominator_ne_zero hx
     cut_submersive := fun i _ _ hx _ _ => levelFamily_cut_submersive contDiff_spikeDenominator
       contDiff_spikeHeight spikeDenominator_ne_zero i hx },
    rfl, rfl, not_isBounded_spike_standard⟩

/-- A closed family of single points that escapes over a compact piece of the simplex is not
fibrewise bounded in the sense of bordisms: it is not proper. -/
theorem not_exists_hyperbola {k : Fin 0 → ℕ} :
    ¬ ∃ σ : FibPBordSimplex 1 0 0 k 1, σ.M = hyperbola := by
  rintro ⟨σ, hM⟩
  obtain ⟨K, hKc, hK⟩ := not_isCompact_hyperbola
  exact hK (hM ▸ σ.proper K (fun _ _ i => i.elim0) hKc)

/-- These points form a closed set submersed onto the simplex, and each member is bounded. -/
theorem hyperbola_other_clauses :
    IsClosed hyperbola ∧
      (∀ x ∈ hyperbola, IsSubmersiveOnAt (0 + 1) (Total.toAmbient '' hyperbola) (simplexProj 1 0 1)
        (simplexDirection 1) x.toAmbient) ∧
      ∀ s : ExtSimplex 1,
        Bornology.IsBounded (Prod.fst '' {x : Total 1 0 1 | x ∈ hyperbola ∧ x.2.2 = s}) :=
  ⟨isClosed_hyperbola, fun _ hx => hyperbola_submersion hx,
    fun s => ((hyperbola_fibre_subsingleton s).finite.image _).isBounded⟩

/-- The closedness of a fibrewise bounded family is a consequence of its properness: a set that
is proper over the boxes contains each point of its closure that lies over them. -/
theorem mem_of_mem_closure_of_proper (I : ∀ i : Fin d, IntSimplex (k i) l) {M : Set (Total r d l)}
    (hp : ∀ K : Set ((Fin d → ℝ) × ExtSimplex l), K ⊆ boxFamily I → IsCompact K →
      IsCompact (M ∩ Prod.snd ⁻¹' K))
    {x : Total r d l} (hx : x ∈ closure M) (hbox : x.2 ∈ boxFamily I) : x ∈ M :=
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  mem_of_mem_closure_of_isCompact_inter_preimage (isOpen_boxes I) hp hx hbox

/-- A family does not fill the whole space around the boxes. -/
theorem ne_univ {k : Fin (d + 1) → ℕ} (σ : FibPBordSimplex r n (d + 1) k l) : σ.M ≠ Set.univ := by
  intro h
  have hx : (((0 : Fin r → ℝ), (fun i => (σ.I i).a 0 (ExtSimplex.vertex 0) - 1),
      ExtSimplex.vertex 0) : Total r (d + 1) l) ∈ σ.M := h ▸ Set.mem_univ _
  have := (σ.subset_box _ hx 0).1
  linarith

/-- A piece of the plane that stays clear both of the boxes and of the standard simplex is no
family with those boxes: every member lies over its box, also outside the standard simplex. -/
theorem not_exists_outside :
    ¬ ∃ σ : FibPBordSimplex 0 1 1 (fun _ => 0) 1,
      σ.I = unitBox ∧ σ.M = {x | 2 < x.2.2.1 0 ∧ 5 < x.2.1 0} := by
  rintro ⟨σ, hI, hM⟩
  let x : Total 0 1 1 :=
    (0, fun _ => 6, ⟨![3, -2], by rw [Fin.sum_univ_two]; norm_num⟩)
  have hx : x ∈ σ.M := by
    rw [hM]
    constructor <;> norm_num [x]
  have h := (σ.subset_box x hx 0).2
  simp [hI, unitBox, x] at h

/-- Over a single interval in a direction followed by at least `n` further ones a bordism over a
point is empty, as it has to be cut there. -/
theorem eq_empty_of_lt_of_eq_zero (σ : FibPBordSimplex r n d k 0) (i : Fin d) (h : n + i < d)
    (hk : k i = 0) : σ.M = ∅ := by
  obtain ⟨τ, -, hM⟩ := exists_pbord_zero σ
  rw [← hM]
  exact PBordSimplexSanity.eq_empty_of_lt_of_eq_zero τ i h hk

/-- A point lies in none of the intervals of a bordism in the line, end points included, as it
is not cut transversally there. -/
theorem not_point_in_interval {k : Fin 1 → ℕ} (σ : FibPBordSimplex 0 0 1 k 0)
    (hM : σ.M = {x | x.2.1 0 = 1 / 2}) (j : Fin (k 0 + 1)) (s : ExtSimplex 0) :
    ¬ ((σ.I 0).a j s ≤ 1 / 2 ∧ 1 / 2 ≤ (σ.I 0).b j s) := by
  obtain ⟨τ, hI, hM'⟩ := exists_pbord_zero σ
  rw [← hI]
  exact PBordSimplexSanity.not_point_in_interval τ (hM'.trans hM) j s

/-- The cup, a bordism from the empty set to two points with a critical point of its height in the
gap between its two intervals, is a fibrewise bounded family over a point. -/
theorem exists_cup :
    ∃ σ : FibPBordSimplex 1 1 1 (fun _ => 1) 0, σ.I = (fun _ => cupIntervals) ∧ σ.M = cupSet :=
  exists_of_pbord PBordSimplex.cup

/-- Cups moving along `V = ℝ` with the parameter form a fibrewise bounded family that is no
family of the library: over each point a bordism from the empty set to two points, with no
common bound. -/
theorem exists_moving_cup :
    ∃ σ : FibPBordSimplex 1 1 1 (fun _ => 1) 1,
      σ.M = {x | x.2.1 0 = 1 / 2 + 2 * (x.1 0 - x.2.2.1 0) ^ 2 ∧ x.2.1 0 < 1} ∧
      ¬ Bornology.IsBounded (Prod.fst '' σ.M) := by
  obtain ⟨τ, -, hτ⟩ := PBordSimplexSanity.exists_pullback (fun _ : Fin 2 => (0 : Fin 1))
    PBordSimplex.cup
  let H : Total 1 1 1 → Fin 1 → ℝ := fun x _ => x.1 0 + x.2.2.1 0
  let G : Ambient 1 1 1 →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => coordV 1 1 1 0 + coordS 1 1 1 0
  have hfam := τ.isFamily.image (b := 1) H
    (fun x _ => ⟨G, G.contDiff, fun u hu => by
      rw [G.fderiv] at hu
      funext i
      rw [Fin.fin_one_eq_zero i]
      simpa [G] using congrFun hu 0,
      Filter.Eventually.of_forall fun z => funext fun i => by simp [G, H, Total.toAmbient]⟩)
    (fun x _ y _ hxy' => by
      have hxy : ((H x, x.2) : Total 1 1 1) = (H y, y.2) := hxy'
      have h2 : x.2 = y.2 := (Prod.ext_iff.1 hxy).2
      have h1 : x.1 0 + x.2.2.1 0 = y.1 0 + y.2.2.1 0 := congrFun (Prod.ext_iff.1 hxy).1 0
      rw [h2, add_left_inj] at h1
      exact Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h1) h2)
  have hM : (fun x : Total 1 1 1 => ((H x, x.2) : Total 1 1 1)) '' τ.M =
      {x | x.2.1 0 = 1 / 2 + 2 * (x.1 0 - x.2.2.1 0) ^ 2 ∧ x.2.1 0 < 1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hτ] at hy
      obtain ⟨h1, h2⟩ := hy
      refine ⟨?_, h2⟩
      show y.2.1 0 = _
      simp only [H, add_sub_cancel_right]
      exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨(fun _ => x.1 0 - x.2.2.1 0, x.2), ?_,
        Prod.ext (funext fun i => ?_) rfl⟩
      · rw [hτ]
        exact ⟨h1, h2⟩
      · show x.1 0 - x.2.2.1 0 + x.2.2.1 0 = x.1 i
        rw [Fin.fin_one_eq_zero i, sub_add_cancel]
  refine ⟨{ I := τ.I
            M := _
            subset_box := hfam.subset_box
            isBounded_fibre := fun s => ?_
            isClosed := fun x hx hbox => hfam.mem_of_mem_closure hx hbox
            proper := hfam.proper
            submersion := hfam.submersion
            cut_submersive := hfam.cut_submersive }, hM, fun hb => ?_⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 τ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨C + |s.1 0|, ?_⟩
    rintro v ⟨_, ⟨⟨y, hy, rfl⟩, hs⟩, rfl⟩
    have hs' : y.2.2 = s := hs
    have hy1 := (norm_le_pi_norm y.1 0).trans (hC _ ⟨y, hy, rfl⟩)
    rw [Real.norm_eq_abs] at hy1
    show ‖H y‖ ≤ _
    simp only [H, pi_norm_const, Real.norm_eq_abs, hs']
    exact (abs_add_le _ _).trans (by linarith)
  · replace hb : Bornology.IsBounded (Prod.fst ''
        {x : Total 1 1 1 | x.2.1 0 = 1 / 2 + 2 * (x.1 0 - x.2.2.1 0) ^ 2 ∧ x.2.1 0 < 1}) := hM ▸ hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    have h := hC _ ⟨((fun _ => C + 1), (fun _ => 1 / 2),
      ⟨![C + 1, -C], by rw [Fin.sum_univ_two]; simp⟩), ⟨by simp, by norm_num⟩, rfl⟩
    rw [pi_norm_const, Real.norm_eq_abs] at h
    linarith [le_abs_self (C + 1)]

/-- A curve in two box directions lies over no interval of the first direction: there it would
have to be submersed onto both directions, not onto the first alone. -/
theorem not_mem_interval_of_curve {k : Fin 2 → ℕ} (σ : FibPBordSimplex r 1 2 k 0)
    (j : Fin (k 0 + 1)) (x : Total r 2 0) (hx : x ∈ σ.M) :
    ¬ ((σ.I 0).a j x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).b j x.2.2) := by
  obtain ⟨τ, hI, hM⟩ := exists_pbord_zero σ
  rw [← hI]
  exact PBordSimplexSanity.not_mem_interval_of_curve τ j x (hM ▸ hx)

/-- Families of points, also points that move with the parameter, lie in none of the intervals,
over no point of the extended simplex: they would have to be submersed onto the box coordinate
and the simplex together, of dimension more than `l`. -/
theorem not_mem_interval_of_points (σ : FibPBordSimplex r 0 d k l) (i : Fin d)
    (j : Fin (k i + 1)) (x : Total r d l) (hx : x ∈ σ.M) :
    ¬ ((σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, c, F, hc, hF, -, hT⟩ := σ.cut_submersive i j x hx h1 h2
  let ψ : ({p : Fin d // i ≤ p} → ℝ) × simplexDirection l →ₗ[ℝ]
      ({p : Fin d // i ≤ p} → ℝ) × (Fin (l + 1) → ℝ) :=
    LinearMap.id.prodMap (simplexDirection l).subtype
  have hle : LinearMap.range ψ ≤
      (LinearMap.ker (fderiv ℝ F x.toAmbient : Ambient r d l →ₗ[ℝ] Fin c → ℝ)).map
        (cutProj r d l i) := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨e, he, hpe⟩ := hT (ψ w) ⟨trivial, w.2.2⟩
    exact ⟨e, LinearMap.mem_ker.2 he, hpe⟩
  have hψ : Function.Injective ψ := fun u v h =>
    Prod.ext (congrArg (fun p => p.1) h :) (Subtype.ext (congrArg (fun p => p.2) h :))
  have hdim := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  rw [LinearMap.finrank_range_of_inj hψ, Module.finrank_prod, finrank_simplexDirection_eq,
    Module.finrank_fintype_fun_eq_card] at hdim
  have hpos : 0 < Fintype.card {j : Fin d // i ≤ j} := Fintype.card_pos_iff.2 ⟨⟨i, le_rfl⟩⟩
  have hker := hF.finrank_ker_add
  omega

/-! ### Structures -/

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The structured family of the library given by a fibrewise bounded one with bounded image. -/
noncomputable def toStr (σ : FibStrSimplex F E r n d k l)
    (h : Bornology.IsBounded (Prod.fst '' σ.M)) : StrSimplex F E r n d k l where
  I := σ.I
  M := σ.M
  subset_box := σ.subset_box
  isBounded := h
  isClosed := σ.isClosed
  proper := σ.proper
  submersion := σ.submersion
  cut_submersive := σ.cut_submersive
  base := σ.base
  continuous_base := σ.continuous_base
  triv := σ.triv
  isHomeomorph_triv := σ.isHomeomorph_triv

omit [NormedSpace ℝ F] [VectorBundle ℝ F E] in
/-- The continuity of the map to `X` is a consequence of the isomorphism of bundles: it is the
isomorphism on the zero vectors, followed by the projection of `E`. -/
theorem continuous_base_of_isHomeomorph {M : Set (Total r d l)} {base : M → X}
    {triv : ∀ x : M, verticalSpace M x ≃ₗ[ℝ] E (base x)}
    (h : IsHomeomorph fun p : verticalBundle M =>
      (TotalSpace.mk' F (⟨p.1.1, p.2.1⟩ : M) (triv ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩) :
        TotalSpace F (Bundle.Pullback base E))) : Continuous base :=
  ((FiberBundle.continuous_proj F E).comp (Pullback.continuous_lift F E base)).comp
    (h.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk
      fun x : M => ⟨x.2, Submodule.zero_mem _⟩))

/-- The library's structured families back: those of the fibrewise bounded ones with bounded
image in `V`, with the same graph. -/
theorem exists_str_iff (σ : FibStrSimplex F E r n d k l) :
    (∃ τ : StrSimplex F E r n d k l, τ.I = σ.I ∧ τ.graphInf = σ.graphInf) ↔
      Bornology.IsBounded (Prod.fst '' σ.M) := by
  refine ⟨fun ⟨τ, _, hG⟩ => ?_, fun h => ⟨toStr σ h, rfl, rfl⟩⟩
  have hM : Total.toInf '' τ.M = Total.toInf '' σ.M := by
    rw [← τ.image_graphInf, ← σ.image_graphInf, hG]
  rw [← Total.toInf_injective.image_injective hM]
  exact τ.isBounded

/-- Every structured family of the library gives a fibrewise bounded one with the same intervals
and graph. -/
theorem exists_of_str (σ : StrSimplex F E r n d k l) :
    ∃ τ : FibStrSimplex F E r n d k l, τ.I = σ.I ∧ τ.graphInf = σ.graphInf :=
  FibStrSimplex.exists_of_strSimplex σ

/-- The fibres of the bundle over a bordism have the dimension of the bordism. -/
theorem finrank_fibre_eq (σ : FibStrSimplex F E r n d k 0) (x : σ.M) :
    Module.finrank ℝ (E (σ.base x)) = n := by
  have h : Bornology.IsBounded (Prod.fst '' σ.M) := by
    refine (σ.isBounded_fibre (ExtSimplex.vertex 0)).subset ?_
    rintro v ⟨y, hy, rfl⟩
    exact ⟨y, ⟨hy, Subsingleton.elim _ _⟩, rfl⟩
  exact StrSimplexSanity.finrank_fibre_eq (toStr σ h) x

/-- The map to `X` is continuous along the parameter too, not only on each member: into a discrete
space it is constant on the family of one point over the whole extended simplex. -/
theorem base_eq_of_points [DiscreteTopology X] {k : Fin 0 → ℕ}
    (σ : FibStrSimplex F E 0 0 0 k l) (hM : σ.M = Set.univ) (x y : σ.M) :
    σ.base x = σ.base y := by
  let g : ℝ → σ.M := fun t => ⟨(0, 0, ⟨(1 - t) • x.1.2.2.1 + t • y.1.2.2.1, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, x.1.2.2.2, y.1.2.2.2]⟩),
    hM ▸ Set.mem_univ _⟩
  have hg : Continuous g := (continuous_const.prodMk
    (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))).subtype_mk _
  have h0 : g 0 = x := Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by simp [g]))))
  have h1 : g 1 = y := Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by simp [g]))))
  rw [← h0, ← h1]
  exact PreconnectedSpace.constant inferInstance (σ.continuous_base.comp hg)

/-- The sliding boxes, framed by their coordinates: a fibrewise bounded framed family, whose
graph sends a vector to its component in `ℝ^d`. -/
theorem exists_framed_slide (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ) :
    ∃ σ : FibStrSimplex (EuclideanSpace ℝ (Fin d))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d))) 1 d d k l,
      σ.I = I ∧ σ.M = slide I c ∧ ∀ q : verticalBundle σ.M,
        σ.total q = ⟨PUnit.unit, WithLp.toLp 2 q.1.2.2⟩ := by
  have hcont : Continuous fun q : verticalBundle (slide I c) =>
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) PUnit.unit
        (slideTriv I c q.1.1 q.2.1 ⟨q.1.2, q.2.2⟩) :
        TotalSpace (EuclideanSpace ℝ (Fin d))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d)))) :=
    (FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin d))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d))) PUnit.unit).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  exact ⟨{ I := I
           M := slide I c
           subset_box := fun _ hx => hx.1
           isBounded_fibre := slide_isBounded_fibre I c
           isClosed := slide_isClosed I c
           proper := slide_proper I c
           submersion := fun _ hx => slide_submersion I c hx
           cut_submersive := fun i _ _ hx _ _ => slide_cut_submersive I c i hx
           base := fun _ => PUnit.unit
           continuous_base := continuous_const
           triv := fun x => slideTriv I c x.1 x.2
           isHomeomorph_triv := isHomeomorph_verticalBundle
             (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d)))
             (fun _ hx => slide_submersion I c hx) (fun _ : slide I c => PUnit.unit)
             (fun x : slide I c => slideTriv I c x.1 x.2) hcont }, rfl, rfl, fun _ => rfl⟩

/-- A framed family of sliding boxes is no framed family of the library. -/
theorem not_exists_str_slide (I : ∀ i : Fin d, IntSimplex (k i) 1) (c : ℝ)
    (σ : FibStrSimplex (EuclideanSpace ℝ (Fin d))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d))) 1 d d k 1) (hM : σ.M = slide I c) :
    ¬ ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin d))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d))) 1 d d k 1,
      τ.I = σ.I ∧ τ.graphInf = σ.graphInf :=
  fun h => not_isBounded_slide I c (hM ▸ (exists_str_iff σ).1 h)

/-- A framing of the unit interval cannot change sign from one point to another. -/
theorem framing_sign_eq
    (σ : FibStrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      0 1 1 (fun _ => 0) 0)
    (hI : σ.I = fun _ => IntSimplex.unitFamily 0 0)
    (hM : σ.M = Prod.snd ⁻¹' boxFamily fun _ : Fin 1 => IntSimplex.unitFamily 0 0) {s s' : ℝ}
    (hq : (((0, fun _ => s, ExtSimplex.vertex 0), (0, fun _ => 1)) :
      Total 0 1 0 × ((Fin 0 → ℝ) × (Fin 1 → ℝ))) ∈ verticalBundle σ.M)
    (hq' : (((0, fun _ => s', ExtSimplex.vertex 0), (0, fun _ => 1)) :
      Total 0 1 0 × ((Fin 0 → ℝ) × (Fin 1 → ℝ))) ∈ verticalBundle σ.M) :
    0 < (σ.total ⟨_, hq⟩).snd 0 * (σ.total ⟨_, hq'⟩).snd 0 :=
  StrSimplexSanity.framing_sign_eq
    (toStr σ (Set.Subsingleton.finite Set.subsingleton_of_subsingleton).isBounded)
    (PBordSimplex.ext hI hM) hq hq'

end CobordismLurie.FibrewiseSimplexSanity
