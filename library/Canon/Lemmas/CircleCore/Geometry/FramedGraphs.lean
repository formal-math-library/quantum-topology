/-
Planar surfaces as framed bordisms, and the levels at which these are cut.
-/
import Canon.Lemmas.CircleCore.Geometry.Circles
import Canon.Lemmas.CircleCore.Geometry.Sites
import Canon.Lemmas.CircleCore.Labels.Values
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSurfaces

/-!
# Framed graphs

A framed bordism that is the graph of a height may be cut only where the height is regular. So a
chain of planar surfaces, each of them the graph of a height, is a planar surface with levels.

## Main definitions

* `AdditionalLemmas.CircleCore.Stack.IsColour Z N β`: the surface of colour `β` in the chain `N` is `Z`.

## Main results

* `AdditionalLemmas.CircleCore.exists_fderiv_ne_zero_of_graph`: heights are regular at the cuts.
* `AdditionalLemmas.CircleCore.Stack.exists_isColour_of_select`: inner levels.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

variable {b b' l m m' : ℕ} {k k' : Fin 3 → ℕ}

/-- Selected levels of a chain of surfaces. -/
theorem objMap_level (g : ⦋b'⦌ ⟶ ⦋b⦌) (N : (Bord m b).Obj) :
    objMap (gridsMap (𝟙 _) (𝟙 _) g) N = StableStrTuple.reindex (levelMap 1 g) N :=
  congrArg (fun t => objMap t N) (grids_map_right (PBordFrGamma 3 3) m (op ⦋1⦌) g.op)

/-- A change of colours of a chain of surfaces. -/
theorem objMap_fold (γ : Fin m → Fin (m' + 1)) (N : (Bord m b).Obj) :
    objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N =
      StableStrTuple.gamma (Fin.cases 0 γ : Fin (m + 1) → Fin (m' + 1)) N :=
  congrArg (fun t => objMap t N)
    (grids_map_gamma (PBordFrGamma 3 3) (SegalGamma.ofFun γ) (op ⦋1⦌) (op ⦋b⦌))

/-- The points of a framed graph. -/
theorem mem_framedGraph {I : ∀ i, IntSimplex (k i) l} {h : (Fin (l + 1) → ℝ) → ℝ × ℝ → ℝ}
    (x : HigherBord.Total 1 3 l) :
    (((x.toInf, 0), ⟨PUnit.unit, 0⟩) : GraphInf (EuclideanSpace ℝ (Fin 3))
      (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l) ∈ framedGraph I h ↔
        x.2 ∈ boxFamily I ∧ h x.2.2.1 (x.1 0, x.2.1 0) = x.2.1 1 := by
  constructor
  · rintro ⟨x', u, hx, hx', -, hz⟩
    obtain rfl : x' = x := HigherBord.Total.toInf_injective (congrArg (fun z => z.1.1) hz)
    exact ⟨hx, hx'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨x, 0, hx, hx', map_zero _, Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_⟩
    · funext i
      change extendZero 1 0 i = 0
      simp [extendZero]
    · rw [map_zero]

/-- Framed graphs over a smaller box. -/
theorem framedGraph_inter {I : ∀ i, IntSimplex (k i) l} {h : (Fin (l + 1) → ℝ) → ℝ × ℝ → ℝ}
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    framedGraph I h ∩ {z | z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)} =
      framedGraph (fun i => (I i).reindex (g i)) h := by
  ext z
  constructor
  · rintro ⟨⟨x, u, -, hx, hu, rfl⟩, hz⟩
    exact ⟨x, u, hz, hx, hu, rfl⟩
  · rintro ⟨x, u, hz, hx, hu, rfl⟩
    exact ⟨⟨x, u, boxFamily_reindex_subset I g hz, hx, hu, rfl⟩, hz⟩

/-- **The height of a framed bordism is regular at its cuts.** -/
theorem exists_fderiv_ne_zero_of_graph (N : StableStrTuple (EuclideanSpace ℝ (Fin 3))
      (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m k l) {β : Fin m}
    {h : (Fin (l + 1) → ℝ) → ℝ × ℝ → ℝ} (hN : N.1.2 β = framedGraph N.1.1 h) {s : ExtSimplex l}
    {x : ℝ} {t : Fin 3 → ℝ} (ht : (t, s) ∈ boxFamily N.1.1) (hx : h s.1 (x, t 0) = t 1)
    {j : Fin (k 1 + 1)} (hj : t 1 ∈ Icc ((N.1.1 1).a j s) ((N.1.1 1).b j s)) :
    ∃ v, fderiv ℝ (h s.1) (x, t 0) v ≠ 0 := by
  obtain ⟨⟨r, hr⟩, -⟩ := N.2
  obtain ⟨σ, hI, hσ⟩ := hr β
  have key : σ.graphInf = framedGraph N.1.1 h := hσ.trans hN
  let X : HigherBord.Total 1 3 l := (fun _ => x, t, s)
  obtain ⟨⟨⟨y, u⟩, hy, hu⟩, hyz⟩ := key.superset ((mem_framedGraph X).2 ⟨ht, hx⟩)
  have hyX : y.toInf = X.toInf := congrArg (fun z => z.1.1) hyz
  have hyX' : y.2 = (t, s) := congrArg Prod.snd hyX
  have hj' : (σ.I 1).a j y.2.2 ≤ y.2.1 1 ∧ y.2.1 1 ≤ (σ.I 1).b j y.2.2 := by
    rw [hyX', hI]
    exact hj
  obtain ⟨hy', c, F, -, hF, -, hF'⟩ := σ.cut_submersive 1 j y hy hj'.1 hj'.2
  obtain ⟨e, he, hew⟩ := hF' (fun _ => 1, 0) ⟨trivial, zero_mem _⟩
  have he₁ : e.2.1 1 = 1 := congrFun (congrArg Prod.fst hew) ⟨1, le_rfl⟩
  have he₂ : e.2.2 = 0 := congrArg Prod.snd hew
  have hv : (e.1, e.2.1) ∈ verticalSpace σ.M y := by
    change (e.1, e.2.1, (0 : Fin (l + 1) → ℝ)) ∈ tangentSpace _ _
    rw [tangentSpace_eq_ker hF hy', ← he₂]
    exact he
  obtain ⟨X', u', -, -, hu', hz⟩ := key.subset ⟨⟨(y, e.1, e.2.1), hy, hv⟩, rfl⟩
  have h₁ : X' = X := HigherBord.Total.toInf_injective ((congrArg (fun z => z.1.1) hz).trans hyX)
  have h₂ : u'.2 = e.2.1 := congrArg (fun z => z.1.2.2) hz
  subst h₁
  exact ⟨_, fun h₀ =>
    one_ne_zero (he₁.symm.trans ((congrFun h₂ 1).symm.trans (hu'.symm.trans h₀)))⟩

namespace Stack

/-- Selected levels of a surface. -/
@[simps]
def select (Z : Stack b) (g : Fin (b' + 1) →o Fin (b + 1)) : Stack b' where
  M := Z.M
  c j := Z.c (g j)
  contDiff := Z.contDiff
  mono := Z.mono.comp g.monotone
  regular j := Z.regular (g j)

/-- The surface of colour `β` in a chain of framed bordisms is `Z`, cut at its levels and along the
lines of the bounding circle. -/
structure IsColour (Z : Stack b) (N : BordFamily m 1 b 0) (β : Fin m) : Prop where
  cuts : N.1.1 = levelCuts Z.c Z.mono 0
  graph : N.1.2 β = framedGraph N.1.1 fun _ => Z.M

variable {Z : Stack b} {N : BordFamily m 1 b 0} {β : Fin m}

theorem IsColour.select (h : Z.IsColour N β) (g : ⦋b'⦌ ⟶ ⦋b⦌) :
    (Z.select g.toOrderHom).IsColour (StableStrTuple.reindex (levelMap 1 g) N) β where
  cuts := by
    refine (congrArg (fun I : ∀ i, IntSimplex (steps 1 b i) 0 =>
      fun i => (I i).reindex (levelMap 1 g i)) h.cuts).trans ?_
    exact funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  graph := (congrArg (· ∩ _) h.graph).trans (framedGraph_inter _)

/-- The points of the surface of a colour. -/
theorem IsColour.mem_iff (h : Z.IsColour N β) {q : ℝ × ℝ} (hq : q.2 ∈ Ioo 0 1) {t : ℝ}
    (ht : t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1)) :
    ((((HigherBord.Total.toInf (r := 1) (fun _ => q.1, ![q.2, t, 1 / 2], ExtSimplex.vertex 0)), 0),
      ⟨PUnit.unit, 0⟩) : GraphInf (EuclideanSpace ℝ (Fin 3))
        (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0) ∈ N.1.2 β ↔ Z.M q = t := by
  rw [h.graph, mem_framedGraph]
  refine and_iff_right fun i => ?_
  rw [h.cuts]
  fin_cases i
  · exact hq
  · exact ht
  · exact ⟨one_half_pos, one_half_lt_one⟩

/-- **A chain is the surface of a stack if this is so without some of its inner levels.** -/
theorem exists_isColour_of_select {c : Fin (b + 1) → ℝ} {hc : Monotone c}
    (hN : N.1.1 = levelCuts c hc 0) {g : ⦋b'⦌ ⟶ ⦋b⦌} (h₀ : g.toOrderHom 0 = 0)
    (h₁ : g.toOrderHom (Fin.last _) = Fin.last _) {S : Stack b'} (hS : S.IsInside plate)
    (h : S.IsColour (StableStrTuple.reindex (levelMap 1 g) N) β) :
    ∃ Z : Stack b, Z.M = S.M ∧ Z.c = c ∧ Z.IsColour N β := by
  have hI : (fun i => (N.1.1 i).reindex (levelMap 1 g i)) = levelCuts S.c S.mono 0 := h.cuts
  have hc' (j) : S.c j = c (g.toOrderHom j) := by
    have e := congrArg (fun I : ∀ i, IntSimplex (steps 1 b' i) 0 =>
      (I 1).a j (ExtSimplex.vertex 0)) hI
    rw [hN] at e
    exact e.symm
  have h₀' : S.c 0 = c 0 := (hc' 0).trans (congrArg c h₀)
  have h₁' : S.c (Fin.last _) = c (Fin.last _) := (hc' _).trans (congrArg c h₁)
  have hbox : (boxFamily fun i => (N.1.1 i).reindex (levelMap 1 g i)) = boxFamily N.1.1 := by
    rw [hI, hN]
    ext z
    refine forall_congr' fun i => ?_
    fin_cases i
    · exact Iff.rfl
    · change S.c 0 < _ ∧ _ < S.c (Fin.last _) + 1 ↔ c 0 < _ ∧ _ < c (Fin.last _) + 1
      rw [h₀', h₁']
    · exact Iff.rfl
  have hgraph : N.1.2 β = framedGraph N.1.1 fun _ => S.M := by
    refine (inter_eq_left.2 fun z hz => ?_).symm.trans (h.graph.trans ?_)
    · obtain ⟨⟨r, hr⟩, -⟩ := N.2
      obtain ⟨σ, hσ, hσ'⟩ := hr β
      obtain ⟨y, rfl⟩ := hσ'.superset hz
      exact hbox.superset (hσ ▸ σ.subset_box _ y.2.1)
    · ext z
      exact exists_congr fun x => exists_congr fun u => and_congr_left' (Set.ext_iff.1 hbox _)
  refine ⟨⟨S.M, c, S.contDiff, hc, fun j q hq => ?_⟩, rfl, rfl, hN, hgraph⟩
  by_cases h₂ : S.M q = S.c 0
  · exact S.regular 0 q (h₂ ▸ ⟨le_rfl, (lt_add_one _).le⟩)
  by_cases h₃ : S.M q = S.c (Fin.last _) + 1
  · exact S.regular (Fin.last _) q ⟨(lt_add_one _).le.trans_eq h₃.symm, h₃.le⟩
  have h₄ : S.M q ≤ S.c (Fin.last _) + 1 :=
    hq.2.trans (h₁' ▸ add_le_add_left (hc (Fin.le_last j)) 1)
  have h₅ : S.c 0 ≤ S.M q := (h₀' ▸ hc (Fin.zero_le j)).trans hq.1
  have h₆ := mem_Ioo_of_mem_plate (interior_subset (hS q h₄))
  refine exists_fderiv_ne_zero_of_graph N hgraph (s := ExtSimplex.vertex 0)
    (t := ![q.2, S.M q, 1 / 2]) (x := q.1) (fun i => ?_) rfl (j := j) ?_
  · rw [hN]
    fin_cases i
    · exact ⟨(show (0 : ℝ) < 1 / 4 by norm_num).trans h₆.1,
        h₆.2.trans (show (3 / 4 : ℝ) < 1 by norm_num)⟩
    · exact ⟨h₀'.symm.trans_lt (lt_of_le_of_ne h₅ (Ne.symm h₂)),
        (lt_of_le_of_ne h₄ h₃).trans_eq (congrArg (· + 1) h₁')⟩
    · exact ⟨one_half_pos, one_half_lt_one⟩
  · rw [hN]
    exact hq

theorem IsColour.c_eq {Z' : Stack b} {N' : BordFamily m' 1 b 0} {β' : Fin m'} (h : Z.IsColour N β)
    (h' : Z'.IsColour N' β') (hN : N.1.1 = N'.1.1) : Z.c = Z'.c :=
  funext fun j => congrArg (fun I : ∀ i, IntSimplex (steps 1 b i) 0 =>
    (I 1).a j (ExtSimplex.vertex 0)) (h.cuts.symm.trans (hN.trans h'.cuts))

/-- **A single colour of a chain.** -/
theorem isColour_gamma_iff {f : Fin (m + 1) → Fin (m' + 1)} {j : Fin m'}
    (hf : ∀ β', f β'.succ = j.succ ↔ β' = β) :
    Z.IsColour (StableStrTuple.gamma f N) j ↔ Z.IsColour N β := by
  have e : (StableStrTuple.gamma f N).1.2 j = N.1.2 β := by
    change ⋃ β', ⋃ (_ : f β'.succ = j.succ), N.1.2 β' = _
    simp only [hf, iUnion_iUnion_eq_left]
  exact ⟨fun h => ⟨h.cuts, e.symm.trans h.graph⟩, fun h => ⟨h.cuts, e.trans h.graph⟩⟩

end Stack

end AdditionalLemmas.CircleCore

end
