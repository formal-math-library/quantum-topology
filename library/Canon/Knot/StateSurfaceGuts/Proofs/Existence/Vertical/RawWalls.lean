/-
Walls from squares with their vertical sides on chords.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Cutting
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Walls
import Canon.Lemmas.SkeinStructure.Guts.SquareReparam
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Squares between chords

Squares that cut a surface in the balls become walls after sliding along their vertical lines, as
soon as each vertical side fills a chord on a side or lies on the parabolic part.  A two-sided
band gives its squares their two-sided neighbourhoods in the balls.

## Main results

* `SkeinStructure.Guts.Chords.exists_range_eq`: an arc of the trace between rim points is a chord.
* `SkeinStructure.Guts.Chords.exists_collar`: the collar of a square.
* `SkeinStructure.Guts.Chords.nonempty_walls`: the walls from the squares.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m} {S : Set X}

/-- A vertical line of a square. -/
def verticalSide (c : C(I × I, X)) (a : I) : C(I, X) :=
  c.comp ⟨fun u => (a, u), by fun_prop⟩

/-- A vertical side of a raw square fills a chord on a side or is parabolic between two circles. -/
def Chords.IsRawEnd (K : Chords D S) (c : C(I × I, X)) (a : I) : Prop :=
  (∃ l b, range (verticalSide c a) = D.side (K.disc l) b '' range (K.chord l)) ∨
    ((∀ u, c (a, u) ∈ parabolic P ∧ ∀ i b z, c (a, u) ≠ D.side i b z) ∧
      ¬ JoinedIn (P ∩ parabolic P) (c (a, 0)) (c (a, 1)))

namespace Chords

variable (K : Chords D S)

/-- The two sides of the discs differ, and within one the points. -/
theorem _root_.SkeinStructure.Guts.DiscSystem.side_eq_side_iff {i i' : Fin m} {b b' : Bool}
    {z z' : closedBall (0 : ℂ) 1} :
    D.side i b z = D.side i' b' z' ↔ i = i' ∧ b = b' ∧ z = z' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  obtain rfl : i = i' := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab i).injective h)
  refine ⟨rfl, ?_, h1⟩
  revert h2
  cases b <;> cases b' <;> norm_num [DiscSystem.height]

/-- **An arc of the trace between two rim points is a chord.** -/
theorem exists_range_eq (i : Fin m) {γ : C(I, closedBall (0 : ℂ) 1)} (hγ : Function.Injective γ)
    (htr : ∀ u, ∃ k, K.disc k = i ∧ γ u ∈ range (K.chord k)) (h0 : ‖(γ 0 : ℂ)‖ = 1)
    (h1 : ‖(γ 1 : ℂ)‖ = 1) : ∃ k, K.disc k = i ∧ range γ = range (K.chord k) := by
  let C : {k // K.disc k = i} → Set (closedBall (0 : ℂ) 1) := fun k => range (K.chord k.1)
  obtain ⟨k₀, hk₀, hγ₀⟩ := htr 0
  have hC : connectedComponentIn (⋃ k, C k) (γ 0) = C ⟨k₀, hk₀⟩ :=
    connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      (fun k => isConnected_range (K.chord k.1).continuous)
      (fun k => (isCompact_range (K.chord k.1).continuous).isClosed)
      (fun k l h => K.disjoint_chord (fun h' => h (Subtype.ext h')) (k.2.trans l.2.symm)) hγ₀
  have hsub : range γ ⊆ range (K.chord k₀) := fun x hx => hC.subset
    ((isPreconnected_range γ.continuous).subset_connectedComponentIn (mem_range_self 0)
      (range_subset_iff.2 fun u => let ⟨k, hk, h⟩ := htr u; mem_iUnion.2 ⟨⟨k, hk⟩, h⟩) hx)
  refine ⟨k₀, hk₀, Subset.antisymm hsub ?_⟩
  have hg : ∀ u, ∃ v, K.chord k₀ v = γ u := fun u => hsub (mem_range_self u)
  choose g hg using hg
  have hgc : Continuous g := (K.isEmbedding_chord k₀).continuous_iff.2 (by
    rw [show ⇑(K.chord k₀) ∘ g = ⇑γ from funext hg]
    exact γ.continuous)
  have hend : ∀ u, ‖(γ u : ℂ)‖ = 1 → g u = 0 ∨ g u = 1 := fun u hu =>
    (K.norm_chord k₀ (g u)).1 (by rwa [hg])
  have hne : g 0 ≠ g 1 := fun h => zero_ne_one (α := I) (hγ (by rw [← hg, ← hg, h]))
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, hu⟩ : v ∈ range g := by
    rcases hend 0 h0 with e0 | e0 <;> rcases hend 1 h1 with e1 | e1
    · exact absurd (e0.trans e1.symm) hne
    · exact intermediate_value_univ (0 : I) 1 hgc (by rw [e0, e1]; exact ⟨v.2.1, v.2.2⟩)
    · exact intermediate_value_univ (1 : I) 0 hgc (by rw [e0, e1]; exact ⟨v.2.1, v.2.2⟩)
    · exact absurd (e0.trans e1.symm) hne
  exact ⟨u, by rw [← hg u, hu]⟩

/-- **A vertical side on a side of a disc in the surface between two points of `P` fills a
chord.** -/
theorem exists_side_eq [T2Space X] {c : C(I × I, X)} (hc : Function.Injective c)
    (hcP : ∀ p, c p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) {a : I} {i : Fin m} {b : Bool}
    (hside : ∀ u, ∃ z, D.side i b z = c (a, u) ∧ D.slab i (z, 0) ∈ S) :
    ∃ l, K.disc l = i ∧ range (verticalSide c a) = D.side i b '' range (K.chord l) := by
  choose z hz hzS using hside
  have hemb : IsEmbedding (D.side i b) :=
    (D.isOpenEmbedding_slab i).isEmbedding.comp (isEmbedding_prodMkLeft _)
  have hzc : Continuous z := hemb.continuous_iff.2 (by
    rw [show D.side i b ∘ z = fun u => c (a, u) from funext hz]
    fun_prop)
  have hzi : Function.Injective z := fun u v h =>
    congrArg Prod.snd (hc (show c (a, u) = c (a, v) by rw [← hz, ← hz, h]))
  have hrim : ∀ u, u = 0 ∨ u = 1 → ‖(z u : ℂ)‖ = 1 := fun u hu =>
    ((D.slab_mem_iff i (z u, DiscSystem.height b)).1
      (by rw [show D.slab i (z u, DiscSystem.height b) = c (a, u) from hz u]
          exact (hcP _).2 hu)).1
  obtain ⟨l, hl, hr⟩ := K.exists_range_eq i (γ := ⟨z, hzc⟩) hzi
    (fun u => (K.slab_mem_iff i _ 0 (by norm_num)).1 (hzS u)) (hrim 0 (Or.inl rfl))
    (hrim 1 (Or.inr rfl))
  refine ⟨l, hl, ?_⟩
  rw [← hr, ← range_comp]
  exact congrArg range (funext fun u => (hz u).symm)

variable [T2Space X]

/-- **A square of a two-sided band has a collar in the balls.** -/
theorem exists_collar {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [LocallyConnectedSpace A] {e : A × ℝ → X} (he : IsOpenEmbedding e)
    (heS : (range fun a => e (a, 0)) ⊆ S) {R : Set X} (hR : IsClosed R)
    (hRd : Disjoint (range fun a => e (a, 0)) R) (hSR : S ⊆ (range fun a => e (a, 0)) ∪ R)
    {c : C(I × I, X)} (hc : IsEmbedding c) {x₀ : X}
    (hcomp : connectedComponentIn ((range fun a => e (a, 0)) ∩ D.cut) x₀ = range c)
    (hside : ∀ p i b z, c p = D.side i b z → p.1 = 0 ∨ p.1 = 1)
    (hvert : ∀ a, a = 0 ∨ a = 1 → K.IsRawEnd c a) :
    ∃ d : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding d ∧ range d ⊆ D.cut ∧
      IsOpen (Subtype.val ⁻¹' range d : Set D.cut) ∧ (range fun z => d (z, 0)) = range c := by
  classical
  let On : Bool → Prop := fun a =>
    ∃ lb : Fin K.count × Bool, range (verticalSide c (if a then 1 else 0)) =
      D.side (K.disc lb.1) lb.2 '' range (K.chord lb.1)
  let n := Fintype.card {a // On a}
  let e₁ := (Fintype.equivFin {a // On a}).symm
  choose lb hlb using fun k : Fin n => (e₁ k).2
  obtain ⟨ψ, -⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ) (F := ℝ × ℝ)
    (by simp [Complex.finrank_real_complex]) (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ) one_ne_zero]) ((convex_Icc 0 1).prod (convex_Icc 0 1))
    (isCompact_Icc.prod isCompact_Icc) ⟨((1 : ℝ) / 2, (1 : ℝ) / 2), by
      rw [interior_prod_eq, interior_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
  let ψ' : closedBall (0 : ℂ) 1 ≃ₜ I × I := ψ.trans (Homeomorph.Set.prod _ _)
  have hmemc : ∀ k u, D.side (K.disc (lb k).1) (lb k).2 (K.chord (lb k).1 u) ∈ range c :=
    fun k u => by
      obtain ⟨v, hv⟩ := (hlb k).symm.subset ⟨_, mem_range_self u, rfl⟩
      exact ⟨_, hv⟩
  have hinj : ∀ k k', lb k = lb k' → k = k' := fun k k' h => by
    refine e₁.injective (Subtype.ext ?_)
    obtain ⟨v, hv⟩ : verticalSide c (if (e₁ k).1 then 1 else 0) 0 ∈
        range (verticalSide c (if (e₁ k').1 then 1 else 0)) := by
      rw [hlb k', ← h, ← hlb k]
      exact mem_range_self 0
    have := congrArg Prod.fst (hc.injective hv)
    revert this
    cases (e₁ k).1 <;> cases (e₁ k').1 <;> simp
  have hprod : ∀ k : Fin n, ∃ U, IsOpen U ∧ range (K.chord (lb k).1) ⊆ U ∧ ∀ z ∈ U, ∀ t,
      |t - DiscSystem.height (lb k).2| < 1 → (D.slab (K.disc (lb k).1) (z, t) ∈
        (range fun a => e (a, 0)) ↔ z ∈ range (K.chord (lb k).1)) := by
    intro k
    refine ⟨(⋃ l ∈ {l | l ≠ (lb k).1 ∧ K.disc l = K.disc (lb k).1}, range (K.chord l))ᶜ,
      ((toFinite _).isClosed_biUnion fun l _ =>
        (isCompact_range (K.chord l).continuous).isClosed).isOpen_compl, ?_, fun z hz t ht => ?_⟩
    · rintro _ ⟨u, rfl⟩ h
      obtain ⟨l, ⟨hl, hl'⟩, hm⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (K.disjoint_chord hl hl') hm (mem_range_self u)
    have hb : ∀ s : ℝ, |s - DiscSystem.height (lb k).2| < 1 → |s| ≤ 2 := fun s hs => by
      have h1 : |DiscSystem.height (lb k).2| = 1 := by cases (lb k).2 <;> simp [DiscSystem.height]
      linarith [abs_sub_abs_le_abs_sub s (DiscSystem.height (lb k).2)]
    constructor
    · intro h
      obtain ⟨l, hl, hzl⟩ := (K.slab_mem_iff _ z t (hb t ht)).1 (heS h)
      by_contra hne
      have hl' : l ≠ (lb k).1 := fun e => hne (e ▸ hzl)
      exact hz (mem_iUnion₂.2 ⟨l, ⟨hl', hl⟩, hzl⟩)
    · rintro ⟨u, rfl⟩
      let h₀ := DiscSystem.height (lb k).2
      let L : Set X := (fun s => D.slab (K.disc (lb k).1) (K.chord (lb k).1 u, s)) ''
        Ioo (h₀ - 1) (h₀ + 1)
      have hL : IsPreconnected L := isPreconnected_Ioo.image _
        ((D.isOpenEmbedding_slab _).continuous.comp (by fun_prop)).continuousOn
      have hLS : L ⊆ (range fun a => e (a, 0)) ∪ R := by
        rintro _ ⟨s, hs, rfl⟩
        exact hSR (K.slab_chord_mem _ u (hb s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)))
      have hcl : IsClosed (range fun a => e (a, 0)) :=
        (isCompact_range (he.continuous.comp (by fun_prop : Continuous fun a : A => (a, (0 : ℝ))))
          ).isClosed
      refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hL _ _ hcl hR hLS
        (by rw [hRd.inter_eq, inter_empty])).resolve_right fun h => ?_)
        ⟨t, ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩, rfl⟩
      have hmem : D.side (K.disc (lb k).1) (lb k).2 (K.chord (lb k).1 u) ∈
          (range fun a => e (a, 0)) :=
        (connectedComponentIn_subset _ _ (hcomp.symm.subset (hmemc k u))).1
      exact disjoint_left.1 hRd hmem (h ⟨h₀, ⟨by linarith, by linarith⟩, rfl⟩)
  obtain ⟨d, h1, h2, h3, h4⟩ := D.exists_wallCollar he hcomp (ψ'.trans hc.toHomeomorph)
    (fun k => (K.disc (lb k).1, (lb k).2)) (fun k => K.chord (lb k).1)
    (fun k => K.isEmbedding_chord _) (fun k => K.norm_chord _) hmemc
    (fun k k' hkk' h => K.disjoint_chord
      (fun hl => hkk' (hinj k k' (Prod.ext hl (Prod.mk.inj h).2))) (congrArg Prod.fst h))
    (by
      rintro _ ⟨⟨a, u⟩, rfl⟩ i b z hz
      obtain ⟨a', rfl⟩ : ∃ a' : Bool, (if a' then 1 else 0) = a :=
        (hside _ i b z hz.symm).elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩
      rcases hvert (if a' then 1 else 0) (by cases a' <;> simp) with ⟨l, b', hl⟩ | ⟨h, -⟩
      · obtain ⟨k, hk⟩ := e₁.surjective ⟨a', (l, b'), hl⟩
        have hmem : verticalSide c (if a' then 1 else 0) u ∈
            D.side (K.disc (lb k).1) (lb k).2 '' range (K.chord (lb k).1) := by
          have := hlb k
          rw [hk] at this
          exact this.subset (mem_range_self u)
        obtain ⟨z', hz', e'⟩ := hmem
        obtain ⟨h1, h2, rfl⟩ := DiscSystem.side_eq_side_iff.1 (e'.trans hz.symm)
        exact ⟨k, Prod.ext h1 h2, hz'⟩
      · exact absurd hz.symm ((h u).2 i b z))
    hprod
  exact ⟨d, h1, h2.trans (connectedComponentIn_subset _ _), h3, h4⟩

/-- **Squares with chords for vertical sides are walls after a slide.** -/
theorem nonempty_walls {n : ℕ} (c : Fin n → C(I × I, X)) (hc : ∀ k, IsEmbedding (c k))
    (hcP : ∀ k p, c k p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) (hU : (⋃ k, range (c k)) = S ∩ D.cut)
    (hd : Pairwise fun k l => Disjoint (range (c k)) (range (c l)))
    (hside : ∀ k p i b z, c k p = D.side i b z → p.1 = 0 ∨ p.1 = 1)
    (hpar : ∀ k p, c k p ∈ parabolic P → p.1 = 0 ∨ p.1 = 1)
    (hvert : ∀ k a, a = 0 ∨ a = 1 → K.IsRawEnd (c k) a)
    (hcol : ∀ k, ∃ d : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding d ∧ range d ⊆ D.cut ∧
      IsOpen (Subtype.val ⁻¹' range d : Set D.cut) ∧ (range fun z => d (z, 0)) = range (c k)) :
    Nonempty (Walls K) := by
  have hψ : ∀ k a, ∃ ψ : C(I, I), Function.Injective ψ ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      ((a = 0 ∨ a = 1) → (∃ l b, K.IsEnd ((verticalSide (c k) a).comp ψ) l b) ∨
        ((∀ u, c k (a, u) ∈ parabolic P ∧ ∀ i b z, c k (a, u) ≠ D.side i b z) ∧
          ¬ JoinedIn (P ∩ parabolic P) (c k (a, 0)) (c k (a, 1)))) := by
    intro k a
    by_cases ha : a = 0 ∨ a = 1
    · rcases hvert k a ha with ⟨l, b, hr⟩ | h
      · let τ : C(I, X) := ⟨fun u => D.side (K.disc l) b (K.chord l u),
          (D.isOpenEmbedding_slab _).continuous.comp (by fun_prop)⟩
        have hσ : Function.Injective (verticalSide (c k) a) := fun u v h =>
          congrArg Prod.snd ((hc k).injective h)
        have hτ : Function.Injective τ := fun u v h =>
          (K.isEmbedding_chord l).injective (DiscSystem.side_eq_side_iff.1 h).2.2
        have hrange : range τ = range (verticalSide (c k) a) := by
          rw [hr, ← range_comp]
          rfl
        obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_increasing_reparam hσ hτ hrange fun u hu => by
          obtain ⟨v, hv⟩ := hrange.subset (mem_range_self u)
          refine ⟨v, (hcP k (a, v)).1 ?_, hv.symm⟩
          rw [show c k (a, v) = τ u from hv]
          refine (D.slab_mem_iff _ _).2 ⟨(K.norm_chord l u).2 hu, ?_⟩
          exact (K.im_pos l u hu).le
        exact ⟨ψ, h1, h2, h3, fun _ => Or.inl ⟨l, b, h4.imp id id⟩⟩
      · exact ⟨ContinuousMap.id I, fun u v h => h, rfl, rfl, fun _ => Or.inr h⟩
    · exact ⟨ContinuousMap.id I, fun u v h => h, rfl, rfl, fun h => absurd h ha⟩
  choose ψ hψi hψ0 hψ1 hψend using hψ
  have hw : ∀ k, ∃ w : C(I × I, X), IsEmbedding w ∧ range w = range (c k) ∧
      (∀ a u, ∃ v : I, w (a, u) = c k (a, v) ∧ (v = 0 ↔ u = 0) ∧ (v = 1 ↔ u = 1)) ∧
      ∀ a, a = 0 ∨ a = 1 → ∀ u, w (a, u) = c k (a, ψ k a u) := fun k => by
    obtain ⟨w, h1, h2, h3, h4, h5⟩ := exists_square_reparam (hc k)
      (fun b => ψ k (if b then 1 else 0)) (fun b => hψi k _) (fun b => hψ0 k _) fun b => hψ1 k _
    refine ⟨w, h1, h2, h3, ?_⟩
    rintro a (rfl | rfl) u
    exacts [h4 u, h5 u]
  choose w hwe hwr hwl hwend using hw
  refine ⟨{
    count := n
    wall := w
    isEmbedding_wall := hwe
    wall_mem_iff := fun k p => ?_
    iUnion_wall := by simp only [hwr, hU]
    disjoint_wall := fun k l h => by simpa only [hwr] using hd h
    side_end := fun k p i b z h => ?_
    parabolic_end := fun k p h => ?_
    vertical := fun k a ha => ?_
    collar := fun k => by simpa only [hwr] using hcol k }⟩
  · obtain ⟨v, hv, h0, h1⟩ := hwl k p.1 p.2
    rw [show w k p = c k (p.1, v) from hv, hcP, h0, h1]
  · obtain ⟨v, hv, -, -⟩ := hwl k p.1 p.2
    exact hside k (p.1, v) i b z (hv.symm.trans h)
  · obtain ⟨v, hv, -, -⟩ := hwl k p.1 p.2
    exact hpar k (p.1, v) ((show w k p = c k (p.1, v) from hv) ▸ h)
  · rcases hψend k a ha with ⟨l, b, h⟩ | ⟨h, hs⟩
    · refine Or.inl ⟨l, b, ?_⟩
      rcases h with h | h
      exacts [Or.inl fun u => (hwend k a ha u).trans (h u),
        Or.inr fun u => (hwend k a ha u).trans (h u)]
    · refine Or.inr ⟨fun u => ?_, ?_⟩
      · rw [hwend k a ha]
        exact h _
      · rw [hwend k a ha, hwend k a ha, hψ0, hψ1]
        exact hs

end Chords

/-- **The open square is open in a surface that holds it.** -/
theorem isOpen_image_openSquare {A : Type*} [TopologicalSpace A] [T2Space A]
    (hA : ∀ a : A, ∃ ψ : OpenPartialHomeomorph A (EuclideanHalfSpace 2), a ∈ ψ.source)
    {f : I × I → A} (hf : Continuous f) (hinj : Function.Injective f) :
    IsOpen (f '' {p | (p.1 ≠ 0 ∧ p.1 ≠ 1) ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}) := by
  let L : closedBall (0 : ℝ × ℝ) 1 → I × I := fun x =>
    (⟨(1 + x.1.1) / 2, by
      have := (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 x.2)).1
      rw [Real.norm_eq_abs, abs_le] at this
      constructor <;> linarith⟩, ⟨(1 + x.1.2) / 2, by
      have := (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 x.2)).2
      rw [Real.norm_eq_abs, abs_le] at this
      constructor <;> linarith⟩)
  have hL : Continuous L := by fun_prop
  have hLi : Function.Injective L := fun x y h => by
    have h1 := congrArg (fun p : I × I => (p.1 : ℝ)) h
    have h2 := congrArg (fun p : I × I => (p.2 : ℝ)) h
    simp only [L] at h1 h2
    exact Subtype.ext (Prod.ext (by linarith) (by linarith))
  have h := Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℝ × ℝ)
    (F := EuclideanSpace ℝ (Fin 2)) (by simp) (ι := Subtype.val) continuous_subtype_val
    Subtype.val_injective hA (hf.comp hL) (hinj.comp hLi)
  convert h using 1
  rw [image_comp]
  congr 1
  ext ⟨a, u⟩
  simp only [mem_ofPred_eq, mem_image, L, Prod.mk.injEq, Prod.norm_def, max_lt_iff,
    Real.norm_eq_abs, abs_lt]
  constructor
  · rintro ⟨⟨ha0, ha1⟩, hu0, hu1⟩
    have a0 := unitInterval.pos_iff_ne_zero.2 ha0
    have a1 := unitInterval.lt_one_iff_ne_one.2 ha1
    have u0 := unitInterval.pos_iff_ne_zero.2 hu0
    have u1 := unitInterval.lt_one_iff_ne_one.2 hu1
    refine ⟨⟨(2 * (a : ℝ) - 1, 2 * (u : ℝ) - 1), mem_closedBall_zero_iff.2
      (norm_prod_le_iff.2 ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩)⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩,
      Subtype.ext (by ring), Subtype.ext (by ring)⟩ <;>
      linarith [show (0 : ℝ) < a from a0, show (a : ℝ) < 1 from a1, show (0 : ℝ) < u from u0,
        show (u : ℝ) < 1 from u1]
  · rintro ⟨x, ⟨⟨x1, x1'⟩, x2, x2'⟩, rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro h <;> have := congrArg Subtype.val h <;>
      simp at this <;> linarith

end SkeinStructure.Guts

end
