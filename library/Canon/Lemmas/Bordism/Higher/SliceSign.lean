/-
The signs of the slices of framed bordisms of dimension three.
-/
import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.FramedSlab
import Canon.Lemmas.Bordism.Higher.FrameParity

/-!
# The signs of the slices of framed bordisms of dimension three

Let a framed bordism of dimension three have no points over the ends of the first of its three
directions.  Its slices, the points at given heights in the other two directions, are finite unions
of disjoint circles, and along them the last two coordinates, read in the frame, make loops of
frames of `ℝ³`.  The sign of a slice is the product of the opposites of the signs of these loops.
All slices have the same sign: the two ends of a framed surface have the same sign, and a slice
moves along a path with its frames.  So every framed bordism without points over the ends has a
sign, an invariant of path components that all faces share and that is multiplicative in disjoint
unions.

## Main definitions

* `HigherBord.GraphInf.HasSign`: a slice of a graph has a given sign.
* `HigherBord.StableStrTuple.EmptyEnds`: there are no points over the ends of the first direction.
* `HigherBord.StableStrTuple.HasSign`, `HigherBord.StableStrTuple.sign`: the sign of all slices.

## Main results

* `HigherBord.StableStrTuple.EmptyEnds.existsUnique_hasSign`: existence and uniqueness of the sign.
* `HigherBord.StableStrTuple.EmptyEnds.hasSign_of_slice`: one slice decides.
* `HigherBord.StableStrTuple.HasSign.spatial`, `HigherBord.StableStrTuple.HasSign.reindex`,
  `HigherBord.StableStrTuple.HasSign.gamma`: the members and the faces of a family, and disjoint
  unions.
* `HigherBord.iff_of_π₀_eq`: invariants of path components.
-/

open CategoryTheory Simplicial Opposite Set Bundle Matrix Skein.FrameSign
open IntegralTransform.Surface

noncomputable section

namespace HigherBord

variable {r m m' l l' : ℕ} {k k' : Fin 3 → ℕ} {q q' : ExtSimplex l} {t t' : ℝ × ℝ} {s s' : ℤˣ}

/-- Over the point `q` of the simplex, the points of a graph at the heights `t` in the last two
directions form finitely many disjoint circles, and the opposites of the signs of the
frames of the last two coordinates along them have the product `s`. -/
def GraphInf.HasSign
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l))
    (q : ExtSimplex l) (t : ℝ × ℝ) (s : ℤˣ) : Prop :=
  ∃ (n : ℕ) (c : C(Fin n × Circle, (ℕ → ℝ) × (Fin 3 → ℝ))) (a b : Fin n × Circle → Fin 3 → ℝ)
    (κ : C(Fin n × Circle, Frame)), Function.Injective c ∧
    (∀ y, y ∈ range c ↔ (∃ v e, (((y.1, y.2, q), v), e) ∈ G) ∧ y.2 1 = t.1 ∧ y.2 2 = t.2) ∧
    (∀ z v e, ((((c z).1, (c z).2, q), v), e) ∈ G →
      a z ⬝ᵥ (e.2 : EuclideanSpace ℝ (Fin 3)).ofLp = v.2 1 ∧
        b z ⬝ᵥ (e.2 : EuclideanSpace ℝ (Fin 3)).ofLp = v.2 2) ∧
    (∀ z, κ z = flagFrame (a z) (b z)) ∧ ∏ i, -loopSign (κ.curry i) = s

/-- The signs of the slices of the graph of a framed family are those of the family. -/
theorem StrSimplex.hasSign_graphInf_iff
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3
      k l) :
    GraphInf.HasSign σ.graphInf q t s ↔ ∃ (n : ℕ) (c : C(Fin n × Circle, σ.M))
      (κ : C(Fin n × Circle, Frame)), Function.Injective c ∧
      (∀ x, x ∈ range c ↔ x.1.2.2 = q ∧ x.1.2.1 1 = t.1 ∧ x.1.2.1 2 = t.2) ∧
      (∀ z, κ z = flagFrame (σ.frameCovec 1 (c z)) (σ.frameCovec 2 (c z))) ∧
      ∏ i, -loopSign (κ.curry i) = s := by
  have hsupp : ∀ y : (ℕ → ℝ) × (Fin 3 → ℝ), (∃ v e, (((y.1, y.2, q), v), e) ∈ σ.graphInf) ↔
      ∃ x ∈ σ.M, x.toInf = (y.1, y.2, q) := fun y => by
    have h := σ.image_graphInf
    constructor
    · rintro ⟨v, e, hy⟩
      exact h.subset ⟨_, hy, rfl⟩
    · intro hy
      obtain ⟨w, hw, hwy⟩ := h.superset hy
      exact ⟨w.1.2, w.2, by rw [← hwy]; exact hw⟩
  constructor
  · rintro ⟨n, c, a, b, κ, hc, hr, hab, hκ, hs⟩
    have h2 : ∀ z, restrictInf r ((c z).1, (c z).2, q) ∈ σ.M ∧
        (restrictInf r ((c z).1, (c z).2, q)).toInf = ((c z).1, (c z).2, q) := fun z => by
      obtain ⟨x, hx, hxz⟩ := (hsupp _).1 ((hr _).1 (mem_range_self z)).1
      rw [← hxz, restrictInf_toInf]
      exact ⟨hx, rfl⟩
    refine ⟨n, ⟨fun z => ⟨_, (h2 z).1⟩, (continuous_restrictInf.comp
      (c.continuous.fst.prodMk (c.continuous.snd.prodMk continuous_const))).subtype_mk _⟩, κ,
      fun z w h => hc ?_, fun x => ⟨?_, fun hx => ?_⟩, fun z => ?_, hs⟩
    · have h3 := (h2 z).2.symm.trans ((congrArg (fun x : σ.M => x.1.toInf) h).trans (h2 w).2)
      exact Prod.ext (Prod.ext_iff.1 h3).1 (Prod.ext_iff.1 (Prod.ext_iff.1 h3).2).1
    · rintro ⟨z, rfl⟩
      exact ⟨rfl, ((hr _).1 (mem_range_self z)).2⟩
    · obtain ⟨z, hz⟩ := (hr (x.1.toInf.1, x.1.2.1)).2
        ⟨(hsupp _).2 ⟨x.1, x.2, by rw [← hx.1]; rfl⟩, hx.2⟩
      refine ⟨z, Subtype.ext ?_⟩
      show restrictInf r ((c z).1, (c z).2, q) = x.1
      rw [hz, ← hx.1]
      exact restrictInf_toInf _
    · rw [hκ]
      congr 1
      · exact eq_frameCovec_of_graphInf fun w hw hwz => (hab z w.1.2 w.2 (by
          rw [← (h2 z).2]; exact hwz ▸ hw)).1
      · exact eq_frameCovec_of_graphInf fun w hw hwz => (hab z w.1.2 w.2 (by
          rw [← (h2 z).2]; exact hwz ▸ hw)).2
  · rintro ⟨n, c, κ, hc, hr, hκ, hs⟩
    have hq : ∀ z, (c z).1.2.2 = q := fun z => ((hr _).1 (mem_range_self z)).1
    have hcz : ∀ z, (c z).1.toInf = ((c z).1.toInf.1, (c z).1.2.1, q) := fun z => by
      rw [← hq z]; rfl
    refine ⟨n, ⟨fun z => ((c z).1.toInf.1, (c z).1.2.1), ?_⟩, _, _, κ, fun z w h => hc
        (Subtype.ext (Total.toInf_injective ?_)), fun y => ⟨?_, ?_⟩, fun z v e he =>
          ⟨frameCovec_dotProduct_of_mem_graphInf he (hcz z).symm,
            frameCovec_dotProduct_of_mem_graphInf he (hcz z).symm⟩, hκ, hs⟩
    · have h := continuous_toInf.comp (continuous_subtype_val.comp c.continuous)
      exact h.fst.prodMk h.snd.fst
    · rw [hcz z, hcz w]
      exact congrArg (fun y : (ℕ → ℝ) × (Fin 3 → ℝ) => (y.1, y.2, q)) h
    · rintro ⟨z, rfl⟩
      exact ⟨(hsupp _).2 ⟨_, (c z).2, hcz z⟩, ((hr _).1 (mem_range_self z)).2⟩
    · rintro ⟨hy, h⟩
      obtain ⟨x, hx, hxy⟩ := (hsupp _).1 hy
      have h1 : x.2.1 = y.2 := congrArg (fun x => x.2.1) hxy
      obtain ⟨z, hz⟩ := (hr ⟨x, hx⟩).2 ⟨congrArg (fun x => x.2.2) hxy, by rw [h1]; exact h⟩
      exact ⟨z, Prod.ext ((congrArg (fun x : σ.M => x.1.toInf.1) hz).trans (congrArg Prod.fst hxy))
        ((congrArg (fun x : σ.M => x.1.2.1) hz).trans h1)⟩

/-- A slice that is a circle has the opposite of the sign of the frames along it. -/
theorem StrSimplex.hasSign_of_circle
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3
      k l) {c : C(Circle, σ.M)} {κ : C(Circle, Frame)} (hc : Function.Injective c)
    (hr : ∀ x, x ∈ range c ↔ x.1.2.2 = q ∧ x.1.2.1 1 = t.1 ∧ x.1.2.1 2 = t.2)
    (hκ : ∀ z, κ z = flagFrame (σ.frameCovec 1 (c z)) (σ.frameCovec 2 (c z))) :
    GraphInf.HasSign σ.graphInf q t (-loopSign κ) :=
  σ.hasSign_graphInf_iff.2 ⟨1, c.comp .snd, κ.comp .snd,
    hc.comp (Prod.snd_injective (α := Fin 1)), fun x =>
      (Prod.snd_surjective.exists (p := fun z => c z = x)).symm.trans (hr x), fun z => hκ z.2,
    Fin.prod_univ_one _⟩

/-- The sign of a slice of a graph depends only on the points over the slice. -/
theorem GraphInf.HasSign.congr
    {G G' : Set
      (GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l)}
    (h : GraphInf.HasSign G q t s)
    (hG : ∀ w : GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l,
      w.1.1.2.2 = q → w.1.1.2.1 1 = t.1 → w.1.1.2.1 2 = t.2 → (w ∈ G ↔ w ∈ G')) :
    GraphInf.HasSign G' q t s := by
  obtain ⟨n, c, a, b, κ, hc, hr, hab, hκ⟩ := h
  refine ⟨n, c, a, b, κ, hc, fun y => (hr y).trans (and_congr_left fun hy => exists_congr fun v =>
    exists_congr fun e => hG _ rfl hy.1 hy.2), fun z v e he => hab z v e ?_, hκ⟩
  have hz := ((hr _).1 (mem_range_self z)).2
  exact (hG _ rfl hz.1 hz.2).2 he

/-- The sign of a slice of a disjoint union is the product of the signs. -/
theorem GraphInf.HasSign.iUnion {ι : Type*} [Fintype ι]
    {G : ι → Set
      (GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l)}
    (hd : Pairwise (Function.onFun Disjoint fun i => GraphInf.support _ _ (G i))) {s : ι → ℤˣ}
    (h : ∀ i, GraphInf.HasSign (G i) q t (s i)) : GraphInf.HasSign (⋃ i, G i) q t (∏ i, s i) := by
  choose n c a b κ hc hr hab hκ hs using h
  have hG : ∀ {i j z v e}, ((((c i z).1, (c i z).2, q), v), e) ∈ G j → j = i := fun he => by
    by_contra hij
    obtain ⟨v', e', he'⟩ := ((hr _ _).1 ⟨_, rfl⟩).1
    exact disjoint_left.1 (hd hij) ⟨_, he, rfl⟩ ⟨_, he', rfl⟩
  have hi : ∀ (i j : Σ i, Fin (n i)) z w, c i.1 (i.2, z) = c j.1 (j.2, w) → i = j ∧ z = w := by
    rintro ⟨i, x⟩ ⟨j, y⟩ z w h
    obtain ⟨v, e, he⟩ := ((hr i _).1 ⟨(x, z), rfl⟩).1
    obtain rfl : i = j := hG (h ▸ he)
    have := Prod.ext_iff.1 (hc i h)
    exact ⟨congrArg _ this.1, this.2⟩
  let e := (Fintype.equivFin (Σ i, Fin (n i))).symm
  refine ⟨_, ⟨fun z => c (e z.1).1 ((e z.1).2, z.2), continuous_prod_of_discrete_left.2 fun i =>
    (c (e i).1).continuous.comp (Continuous.prodMk_right (e i).2)⟩, fun z => a _ ((e z.1).2, z.2),
    fun z => b _ ((e z.1).2, z.2), ⟨fun z => κ (e z.1).1 ((e z.1).2, z.2),
      continuous_prod_of_discrete_left.2 fun i =>
        (κ (e i).1).continuous.comp (Continuous.prodMk_right (e i).2)⟩, fun z w h => ?_,
    fun y => ⟨?_, ?_⟩, fun z v w hw => ?_, fun z => hκ _ _, ?_⟩
  · exact Prod.ext (e.injective (hi _ _ _ _ h).1) (hi _ _ _ _ h).2
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨v, w, hw⟩, h⟩ := (hr (e z.1).1 _).1 ⟨((e z.1).2, z.2), rfl⟩
    exact ⟨⟨v, w, mem_iUnion_of_mem _ hw⟩, h⟩
  · rintro ⟨⟨v, w, hw⟩, h⟩
    obtain ⟨i, hw⟩ := mem_iUnion.1 hw
    obtain ⟨z, hz⟩ := (hr i y).2 ⟨⟨v, w, hw⟩, h⟩
    refine ⟨(e.symm ⟨i, z.1⟩, z.2), ?_⟩
    show c (e (e.symm _)).1 ((e (e.symm _)).2, _) = y
    rw [e.apply_symm_apply]
    exact hz
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    obtain rfl := hG hi
    exact hab _ _ _ _ hi
  · exact (e.prod_comp fun i => -loopSign ((κ i.1).curry i.2)).trans
      ((Fintype.prod_sigma _).trans (Finset.prod_congr rfl fun i _ => hs i))

/-- The heights of the slices of a family: those in the interval `j` of the second direction and
between the ends of the last. -/
def heights (I : ∀ i : Fin 3, IntSimplex (k i) l) (j : Fin (k 1 + 1)) (q : ExtSimplex l) :
    Set (ℝ × ℝ) :=
  Ioo ((I 1).a j q) ((I 1).b j q) ×ˢ Ioo ((I 2).a 0 q) ((I 2).b (Fin.last _) q)

/-- There are slices at heights in every interval. -/
theorem nonempty_heights (I : ∀ i : Fin 3, IntSimplex (k i) l) (j : Fin (k 1 + 1))
    (q : ExtSimplex l) : (heights I j q).Nonempty :=
  .prod (nonempty_Ioo.2 ((I 1).lt j q)) (nonempty_Ioo.2 (((I 2).lt 0 q).trans_le
    ((I 2).b_mono _ _ (Fin.zero_le _) q)))

/-- The slices of a framed family without points over the ends of the first direction, with one
interval in the second direction, have the same sign. -/
theorem StrSimplex.hasSign_of_hasSign
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3
      k l) (h1 : k 1 = 0)
    (hends : ∀ x ∈ σ.M, (σ.I 0).b 0 x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).a (Fin.last _) x.2.2)
    (ht : t ∈ heights σ.I 0 q) (ht' : t' ∈ heights σ.I 0 q')
    (h : GraphInf.HasSign σ.graphInf q t s) : GraphInf.HasSign σ.graphInf q' t' s := by
  have hbox : ∀ {q : ExtSimplex l} {t : ℝ × ℝ}, t ∈ heights σ.I 0 q → ∀ j : Fin 3, 1 ≤ j →
      (![0, t.1, t.2] : Fin 3 → ℝ) j ∈ Ioo ((σ.I j).a 0 q) ((σ.I j).b (Fin.last _) q) := by
    intro q t ht j hj
    fin_cases j
    · exact absurd hj (by decide)
    · show t.1 ∈ Ioo ((σ.I 1).a 0 q) ((σ.I 1).b (Fin.last _) q)
      rw [show Fin.last (k 1) = 0 from Fin.ext h1]
      exact ht.1
    · exact ht.2
  have hslice : ∀ {q : ExtSimplex l} {t : ℝ × ℝ} {x : σ.M},
      x ∈ σ.cutSlice 1 ![0, t.1, t.2] q ↔ x.1.2.2 = q ∧ x.1.2.1 1 = t.1 ∧ x.1.2.1 2 = t.2 := by
    simp [PBordSimplex.cutSlice, Fin.forall_fin_succ]
  obtain ⟨n, c, κ, hc, hr, hκ, hs⟩ := σ.hasSign_graphInf_iff.1 h
  obtain ⟨c', hcc, -, hi, hr'⟩ := σ.exists_map_cutSlice (i₀ := 1) h1 (fun i hi x hx => by
      obtain rfl : i = 0 := by omega
      exact hends x hx) (hbox ht) (hbox ht') c fun z => hslice.2 ((hr _).1 ⟨z, rfl⟩)
  refine σ.hasSign_graphInf_iff.2 ⟨n, c', (σ.cutFrame h1).comp c', hi hc, fun x => ?_,
    fun z => rfl, ?_⟩
  · rw [hr' (Set.ext fun x => (hr x).trans hslice.symm)]
    exact hslice
  · rw [← hs, show κ = (σ.cutFrame h1).comp c from ContinuousMap.ext hκ]
    refine Finset.prod_congr rfl fun i _ => congrArg Neg.neg (loopSign_eq_of_homotopic ?_)
    have hf : ∀ f : C(Fin n × Circle, σ.M), ((σ.cutFrame h1).comp f).curry i =
        (σ.cutFrame h1).comp (f.comp ⟨fun z => (i, z), by fun_prop⟩) :=
      fun f => ContinuousMap.ext fun z => rfl
    rw [hf, hf]
    exact (ContinuousMap.Homotopic.refl _).comp (hcc.symm.comp (.refl _))

/-- A slice of a framed bordism without points over the ends of the first direction has a sign. -/
theorem StrSimplex.exists_hasSign
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3
      k 0) (h1 : k 1 = 0)
    (hends : ∀ x ∈ σ.M, (σ.I 0).b 0 x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).a (Fin.last _) x.2.2)
    {t : ℝ × ℝ} {i : Fin (k 2 + 1)}
    (ht₁ : t.1 ∈ Ioo ((σ.I 1).a 0 (ExtSimplex.vertex 0)) ((σ.I 1).b 0 (ExtSimplex.vertex 0)))
    (ht₂ : t.2 ∈ Ioo ((σ.I 2).a i (ExtSimplex.vertex 0)) ((σ.I 2).b i (ExtSimplex.vertex 0))) :
    ∃ s, GraphInf.HasSign σ.graphInf (ExtSimplex.vertex 0) t s := by
  obtain ⟨n, c, hc, hr⟩ := exists_circles_slice hends ht₂ ht₁
  exact ⟨_, σ.hasSign_graphInf_iff.2 ⟨n, c, (σ.cutFrame h1).comp c, hc, fun x =>
    (hr x).trans (and_iff_right (ExtSimplex.eq_vertex_zero _)).symm, fun _ => rfl, rfl⟩⟩

/-- **The two ends of a framed surface.**  Two slices of a framed bordism without points over the
ends of the first direction, at one height in the last direction, have the same sign. -/
theorem StrSimplex.sign_eq_of_lt
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3
      k 0)
    (hends : ∀ x ∈ σ.M, (σ.I 0).b 0 x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).a (Fin.last _) x.2.2)
    {a b c : ℝ} {i j : Fin (k 1 + 1)} {i' : Fin (k 2 + 1)} (hab : a < b)
    (ha : a ∈ Ioo ((σ.I 1).a i (ExtSimplex.vertex 0)) ((σ.I 1).b i (ExtSimplex.vertex 0)))
    (hb : b ∈ Ioo ((σ.I 1).a j (ExtSimplex.vertex 0)) ((σ.I 1).b j (ExtSimplex.vertex 0)))
    (hc : c ∈ Ioo ((σ.I 2).a i' (ExtSimplex.vertex 0)) ((σ.I 2).b i' (ExtSimplex.vertex 0)))
    (h : GraphInf.HasSign σ.graphInf (ExtSimplex.vertex 0) (a, c) s)
    (h' : GraphInf.HasSign σ.graphInf (ExtSimplex.vertex 0) (b, c) s') : s = s' := by
  obtain ⟨n, c, κ, hc₁, hr, hκ, rfl⟩ := σ.hasSign_graphInf_iff.1 h
  obtain ⟨n', c', κ', hc₁', hr', hκ', rfl⟩ := σ.hasSign_graphInf_iff.1 h'
  have hv : ∀ (P : Prop) (x : σ.M), (x.1.2.2 = ExtSimplex.vertex 0 ∧ P) ↔ P := fun P x =>
    and_iff_right (ExtSimplex.eq_vertex_zero _)
  exact prod_neg_loopSign_eq_of_slab hends hc hab ha hb hc₁ hc₁' (fun x => (hr x).trans (hv _ x))
    (fun x => (hr' x).trans (hv _ x)) hκ hκ'

namespace StableStrTuple

variable (p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
  3 3 m k l) (β : Fin m)

/-- The entry `β` of a tuple has no points over the ends of the first direction. -/
def EmptyEnds : Prop :=
  ∀ w ∈ p.1.2 β, (p.1.1 0).b 0 w.1.1.2.2 ≤ w.1.1.2.1 0 ∧
    w.1.1.2.1 0 ≤ (p.1.1 0).a (Fin.last _) w.1.1.2.2

/-- The entry `β` of a tuple has no points over the ends of the first direction, and all its slices
have the sign `s`. -/
def HasSign (s : ℤˣ) : Prop :=
  p.EmptyEnds β ∧ ∀ q j, ∀ t ∈ heights p.1.1 j q, GraphInf.HasSign (p.1.2 β) q t s

variable {p β}

/-- A point of an entry lies in the box. -/
theorem mem_box
    {w : GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l}
    (hw : w ∈ p.1.2 β) : w.1.1.2 ∈ boxFamily p.1.1 := by
  have h := p.reindex_id
  rw [← h] at hw
  exact hw.2

/-- There are no points over the ends exactly when the faces over the ends are empty. -/
theorem emptyEnds_iff {k' : Fin 3 → ℕ} {g : Fin 2 → ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    (h0 : ∀ e y, g e 0 y = ![0, Fin.last _] e)
    (hg : ∀ e i, i ≠ 0 → g e i 0 = 0 ∧ g e i (Fin.last _) = Fin.last _) :
    p.EmptyEnds β ↔ ∀ e, (p.reindex (g e)).1.2 β = ∅ := by
  constructor
  · intro h e
    refine eq_empty_of_forall_notMem fun w ⟨hw, hb⟩ => ?_
    have hb : (p.1.1 0).a (g e 0 0) w.1.1.2.2 < w.1.1.2.1 0 ∧
      w.1.1.2.1 0 < (p.1.1 0).b (g e 0 (Fin.last _)) w.1.1.2.2 := hb 0
    rw [h0, h0] at hb
    fin_cases e
    · exact (h w hw).1.not_gt hb.2
    · exact (h w hw).2.not_gt hb.1
  · intro h w hw
    have hb := mem_box hw
    have key : ∀ e, ¬ ((p.1.1 0).a (![0, Fin.last _] e) w.1.1.2.2 < w.1.1.2.1 0 ∧
        w.1.1.2.1 0 < (p.1.1 0).b (![0, Fin.last _] e) w.1.1.2.2) := fun e he => by
      refine (h e).subset ⟨hw, fun i => ?_⟩
      show (p.1.1 i).a (g e i 0) _ < _ ∧ _ < (p.1.1 i).b (g e i (Fin.last _)) _
      by_cases hi : i = 0
      · subst hi
        rw [h0, h0]
        exact he
      · rw [(hg e i hi).1, (hg e i hi).2]
        exact hb i
    exact ⟨not_lt.1 fun h => key 0 ⟨(hb 0).1, h⟩, not_lt.1 fun h => key 1 ⟨h, (hb 0).2⟩⟩

/-- A family with an empty member is empty. -/
theorem graph_spatial_eq_empty_iff (v : Fin (0 + 1) → Fin (l + 1)) :
    (p.spatial v).1.2 β = ∅ ↔ p.1.2 β = ∅ := by
  refine ⟨fun h => ?_, fun h => (congrArg (GraphInf.map v ⁻¹' ·) h).trans preimage_empty⟩
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hσ⟩ := hr β
  have hM : σ.M = ∅ := σ.M_eq_empty_of_vertex (v 0) fun x hx hxv => by
    obtain ⟨w, hw, hwx⟩ := σ.image_graphInf.superset (mem_image_of_mem _ hx)
    have hw' : (((w.1.1.1, w.1.1.2.1, ExtSimplex.vertex 0), w.1.2), w.2) ∈ (p.spatial v).1.2 β := by
      show (((_, _, ExtSimplex.map v (ExtSimplex.vertex 0)), _), _) ∈ p.1.2 β
      rw [ExtSimplex.map_vertex, ← hxv, ← hσ, show x.2.2 = w.1.1.2.2 from
        congrArg (fun x => x.2.2) hwx.symm]
      exact hw
    exact notMem_empty _ (h ▸ hw')
  rw [← hσ, ← image_eq_empty, σ.image_graphInf, hM, image_empty]

/-- A family with a member without points over the ends has none. -/
theorem emptyEnds_spatial_iff (v : Fin (0 + 1) → Fin (l + 1)) :
    (p.spatial v).EmptyEnds β ↔ p.EmptyEnds β := by
  let g : Fin 2 → ∀ i : Fin 3,
      Fin ((Fin.cons 0 fun i => k i.succ : Fin 3 → ℕ) i + 1) →o Fin (k i + 1) := fun e =>
    Fin.cases (OrderHom.const _ (![0, Fin.last _] e)) fun i => OrderHom.id
  have hg : ∀ e i, i ≠ 0 → g e i 0 = 0 ∧ g e i (Fin.last _) = Fin.last _ := fun e i => by
    refine Fin.cases (fun h => absurd rfl h) (fun i _ => ⟨rfl, rfl⟩) i
  rw [emptyEnds_iff (g := g) (fun _ _ => rfl) hg, emptyEnds_iff (g := g) (fun _ _ => rfl) hg]
  refine forall_congr' fun e => ?_
  rw [← p.spatial_reindex, graph_spatial_eq_empty_iff]

/-- The points of the bordism under an entry without points over the ends. -/
theorem EmptyEnds.forall_mem (h : p.EmptyEnds β)
    {σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3
      k l}
    (hI : σ.I = p.1.1) (hσ : σ.graphInf = p.1.2 β) :
    ∀ x ∈ σ.M, (σ.I 0).b 0 x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).a (Fin.last _) x.2.2 := by
  intro x hx
  obtain ⟨w, hw, hwx⟩ := σ.image_graphInf.superset (mem_image_of_mem _ hx)
  have := h w (hσ ▸ hw)
  rw [← hI, show w.1.1 = x.toInf from hwx] at this
  exact this

/-- The slices of a face that keeps the ends of the first direction. -/
theorem hasSign_graph_reindex_iff {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    (h0 : g 0 0 = 0 ∧ g 0 (Fin.last _) = Fin.last _)
    (ht₁ : t.1 ∈ Ioo ((p.1.1 1).a (g 1 0) q) ((p.1.1 1).b (g 1 (Fin.last _)) q))
    (ht₂ : t.2 ∈ Ioo ((p.1.1 2).a (g 2 0) q) ((p.1.1 2).b (g 2 (Fin.last _)) q)) :
    GraphInf.HasSign ((p.reindex g).1.2 β) q t s ↔ GraphInf.HasSign (p.1.2 β) q t s := by
  have h : ∀ w : GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l,
      w.1.1.2.2 = q → w.1.1.2.1 1 = t.1 → w.1.1.2.1 2 = t.2 →
        (w ∈ (p.reindex g).1.2 β ↔ w ∈ p.1.2 β) := by
    rintro w rfl h₁ h₂
    refine ⟨fun hw => hw.1, fun hw => ⟨hw, fun i => ?_⟩⟩
    show (p.1.1 i).a (g i 0) _ < _ ∧ _ < (p.1.1 i).b (g i (Fin.last _)) _
    fin_cases i
    · show (p.1.1 0).a (g 0 0) _ < _ ∧ _ < (p.1.1 0).b (g 0 (Fin.last _)) _
      rw [h0.1, h0.2]
      exact mem_box hw 0
    exacts [h₁ ▸ ht₁, h₂ ▸ ht₂]
  exact ⟨fun H => H.congr h, fun H => H.congr fun w h₁ h₂ h₃ => (h w h₁ h₂ h₃).symm⟩

/-- A face that keeps the ends of the first direction has no points over them. -/
theorem EmptyEnds.reindex {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    (h0 : g 0 0 = 0 ∧ g 0 (Fin.last _) = Fin.last _) (h : p.EmptyEnds β) :
    (p.reindex g).EmptyEnds β := fun w hw => by
  have := h w hw.1
  rw [← h0.1, ← h0.2] at this
  exact this

/-- The part of an entry over an interval of the second direction is a framed family with one
interval in this direction. -/
theorem EmptyEnds.exists_strSimplex (he : p.EmptyEnds β) (j : Fin (k 1 + 1)) :
    ∃ (r : ℕ) (k' : Fin 3 → ℕ)
      (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
        r 3 3 k' l), k' 1 = 0 ∧
      (∀ x ∈ σ.M, (σ.I 0).b 0 x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).a (Fin.last _) x.2.2) ∧
      heights σ.I 0 = heights p.1.1 j ∧ ∀ q, ∀ t ∈ heights p.1.1 j q, ∀ s,
        GraphInf.HasSign σ.graphInf q t s ↔ GraphInf.HasSign (p.1.2 β) q t s := by
  let k' : Fin 3 → ℕ := Fin.cons (k 0) (Fin.cons 0 fun i => k i.succ.succ)
  let g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1) :=
    Fin.cases OrderHom.id (Fin.cases (OrderHom.const _ j) fun _ => OrderHom.id)
  obtain ⟨r, hr⟩ := (p.reindex g).2.1
  obtain ⟨σ, hI, hσ⟩ := hr β
  refine ⟨r, k', σ, rfl, (he.reindex ⟨rfl, rfl⟩).forall_mem hI hσ, ?_, fun q t ht s => ?_⟩
  · rw [hI]
    rfl
  · rw [hσ]
    exact hasSign_graph_reindex_iff ⟨rfl, rfl⟩ ht.1 ht.2

/-- The slices at heights in one interval of the second direction have the same sign. -/
theorem EmptyEnds.hasSign_of_hasSign (he : p.EmptyEnds β) {j : Fin (k 1 + 1)}
    (ht : t ∈ heights p.1.1 j q) (ht' : t' ∈ heights p.1.1 j q')
    (h : GraphInf.HasSign (p.1.2 β) q t s) : GraphInf.HasSign (p.1.2 β) q' t' s := by
  obtain ⟨r, k', σ, h1, hσ, hj, hs⟩ := he.exists_strSimplex j
  rw [← hs q t ht] at h
  rw [← hs q' t' ht']
  rw [← hj] at ht ht'
  exact σ.hasSign_of_hasSign h1 hσ ht ht' h

/-- Every slice has a sign. -/
theorem EmptyEnds.exists_hasSign_graph (he : p.EmptyEnds β) {j : Fin (k 1 + 1)}
    (ht : t ∈ heights p.1.1 j q) : ∃ s, GraphInf.HasSign (p.1.2 β) q t s := by
  let v : Fin (0 + 1) → Fin (l + 1) := fun _ => 0
  obtain ⟨r, k', σ, h1, hσ, hj, hs⟩ := ((emptyEnds_spatial_iff v).2 he).exists_strSimplex j
  obtain ⟨t₁, ht₁⟩ := exists_between ((σ.I 1).lt 0 (ExtSimplex.vertex 0))
  obtain ⟨t₂, ht₂⟩ := exists_between ((σ.I 2).lt 0 (ExtSimplex.vertex 0))
  obtain ⟨s, h⟩ := σ.exists_hasSign h1 hσ (t := (t₁, t₂)) ht₁ ht₂
  have ht' : (t₁, t₂) ∈ heights σ.I 0 (ExtSimplex.vertex 0) :=
    ⟨ht₁, ht₂.1, ht₂.2.trans_le ((σ.I 2).b_mono _ _ (Fin.zero_le _) _)⟩
  rw [hj] at ht'
  exact ⟨s, he.hasSign_of_hasSign (q := ExtSimplex.map v (ExtSimplex.vertex 0)) ht' ht
    ((hs _ _ ht' _).1 h)⟩

/-- All slices have the same sign. -/
theorem EmptyEnds.sign_unique (he : p.EmptyEnds β) {i j : Fin (k 1 + 1)}
    (ht : t ∈ heights p.1.1 i q) (ht' : t' ∈ heights p.1.1 j q')
    (h : GraphInf.HasSign (p.1.2 β) q t s) (h' : GraphInf.HasSign (p.1.2 β) q' t' s') :
    s = s' := by
  wlog hij : i ≤ j generalizing i j q q' t t' s s'
  · exact (this ht' ht h' h (le_of_not_ge hij)).symm
  let v : Fin (0 + 1) → Fin (l + 1) := fun _ => 0
  let x := ExtSimplex.map v (ExtSimplex.vertex 0)
  obtain ⟨r, hr⟩ := (p.spatial v).2.1
  obtain ⟨σ, hI, hσ⟩ := hr β
  obtain ⟨c, hc⟩ := exists_between ((p.1.1 2).lt 0 x)
  have hc' : c ∈ Ioo ((p.1.1 2).a 0 x) ((p.1.1 2).b (Fin.last _) x) :=
    ⟨hc.1, hc.2.trans_le ((p.1.1 2).b_mono _ _ (Fin.zero_le _) _)⟩
  have ha := (p.1.1 1).lt i x
  have hb := (p.1.1 1).lt j x
  have hab := (p.1.1 1).a_mono i j hij x
  have hab' := (p.1.1 1).b_mono i j hij x
  have hA : (2 * (p.1.1 1).a i x + (p.1.1 1).b i x) / 3 ∈ Ioo ((p.1.1 1).a i x) ((p.1.1 1).b i x) :=
    ⟨by linarith, by linarith⟩
  have hB : ((p.1.1 1).a j x + 2 * (p.1.1 1).b j x) / 3 ∈ Ioo ((p.1.1 1).a j x) ((p.1.1 1).b j x) :=
    ⟨by linarith, by linarith⟩
  have h := he.hasSign_of_hasSign ht (t' := (_, _)) ⟨hA, hc'⟩ h
  have h' := he.hasSign_of_hasSign ht' (t' := (_, _)) ⟨hB, hc'⟩ h'
  have hlt : (2 * (p.1.1 1).a i x + (p.1.1 1).b i x) / 3 <
      ((p.1.1 1).a j x + 2 * (p.1.1 1).b j x) / 3 := by linarith
  refine σ.sign_eq_of_lt (((emptyEnds_spatial_iff v).2 he).forall_mem hI hσ) (i := i) (j := j)
    (i' := 0) (c := c) hlt ?_ ?_ ?_ ?_ ?_ <;> first | rw [hI] | rw [hσ]
  exacts [hA, hB, hc, h, h']

/-- One slice decides. -/
theorem EmptyEnds.hasSign_of_slice (he : p.EmptyEnds β) {j : Fin (k 1 + 1)}
    (ht : t ∈ heights p.1.1 j q) (h : GraphInf.HasSign (p.1.2 β) q t s) : p.HasSign β s :=
  ⟨he, fun _ _ _ ht' => (he.exists_hasSign_graph ht').elim fun _ h' =>
    he.sign_unique ht ht' h h' ▸ h'⟩

/-- **The sign of a framed bordism.**  An entry of a tuple of framed bordisms without points over
the ends of the first direction has exactly one sign. -/
theorem EmptyEnds.existsUnique_hasSign (he : p.EmptyEnds β) : ∃! s, p.HasSign β s := by
  obtain ⟨t, ht⟩ := nonempty_heights p.1.1 0 (ExtSimplex.vertex 0)
  obtain ⟨s, h⟩ := he.exists_hasSign_graph ht
  exact ⟨s, he.hasSign_of_slice ht h, fun s' h' => he.sign_unique ht ht (h'.2 _ _ _ ht) h⟩

/-- The members of a family have the sign of the family. -/
theorem HasSign.spatial (h : p.HasSign β s) (v : Fin (l' + 1) → Fin (l + 1)) :
    (p.spatial v).HasSign β s :=
  ⟨fun _ hw => h.1 _ hw, fun q j t ht => h.2 (ExtSimplex.map v q) j t ht⟩

/-- The faces that keep the ends of the first direction have the same sign. -/
theorem HasSign.reindex {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)}
    (h0 : g 0 0 = 0 ∧ g 0 (Fin.last _) = Fin.last _) (h : p.HasSign β s) :
    (p.reindex g).HasSign β s := by
  refine ⟨h.1.reindex h0, fun q j t ht => ?_⟩
  have ht₁ : t.1 ∈ Ioo ((p.1.1 1).a (g 1 j) q) ((p.1.1 1).b (g 1 j) q) := ht.1
  have ht₂ : t.2 ∈ Ioo ((p.1.1 2).a (g 2 0) q) ((p.1.1 2).b (g 2 (Fin.last _)) q) := ht.2
  refine (hasSign_graph_reindex_iff h0 ?_ ht₂).2 (h.2 q (g 1 j) t ⟨ht₁, ?_⟩)
  · exact ⟨((p.1.1 1).a_mono _ _ ((g 1).monotone (Fin.zero_le j)) q).trans_lt ht₁.1,
      ht₁.2.trans_le ((p.1.1 1).b_mono _ _ ((g 1).monotone (Fin.le_last j)) q)⟩
  · exact ⟨((p.1.1 2).a_mono _ _ (Fin.zero_le _) q).trans_lt ht₂.1,
      ht₂.2.trans_le ((p.1.1 2).b_mono _ _ (Fin.le_last _) q)⟩

/-- The sign of a disjoint union is the product of the signs. -/
theorem HasSign.gamma {s : Fin m → ℤˣ} (h : ∀ β, p.HasSign β (s β))
    (f : Fin (m + 1) → Fin (m' + 1)) (j : Fin m') :
    (p.gamma f).HasSign j (∏ β, if f β.succ = j.succ then s β else 1) := by
  refine ⟨fun w hw => ?_, fun q i t ht => ?_⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hw
    exact (h β).1 w (mem_iUnion.1 hβ).2
  · have h1 : (p.gamma f).1.2 j = ⋃ β : {β : Fin m // f β.succ = j.succ}, p.1.2 β :=
      (iUnion_subtype _ fun β : {β : Fin m // f β.succ = j.succ} => p.1.2 β).symm
    have h2 : (∏ β, if f β.succ = j.succ then s β else 1) =
        ∏ β : {β : Fin m // f β.succ = j.succ}, s β := by
      rw [← Finset.prod_filter]
      exact Finset.prod_subtype _ (fun β => Finset.mem_filter_univ β) _
    rw [h1, h2]
    refine .iUnion (fun a b hab => ?_) fun β => (h β).2 q i t ht
    have hab : a.1 ≠ b.1 := Subtype.coe_ne_coe.2 hab
    exact p.2.2 hab

open Classical in
/-- The sign of an entry without points over the ends of the first direction, and `1` for the
others. -/
def sign (p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
    3 3 m k l) (β : Fin m) : ℤˣ :=
  if h : ∃ s, p.HasSign β s then h.choose else 1

/-- The sign of an entry is the one that its slices have. -/
theorem HasSign.sign_eq (h : p.HasSign β s) : p.sign β = s := by
  have h' : ∃ s, p.HasSign β s := ⟨s, h⟩
  rw [sign, dif_pos h']
  exact h.1.existsUnique_hasSign.unique h'.choose_spec h

/-- An entry without points over the ends of the first direction has its sign. -/
theorem EmptyEnds.hasSign_sign (he : p.EmptyEnds β) : p.HasSign β (p.sign β) := by
  obtain ⟨s, h, -⟩ := he.existsUnique_hasSign
  exact h.sign_eq.symm ▸ h

end StableStrTuple

section PathComponents

variable {m : HigherCat.SegalGamma} {K : Fin 3 → SimplexCategory}
  {p q : (((PBordFrGamma 3 3).obj m).obj (op K)) _⦋0⦌}

/-- A property of framed families that can be seen on a member of the family is an invariant of path
components. -/
theorem iff_of_π₀_eq
    {P : ∀ l, StableStrTuple (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
      3 3 m (fun i => (K i).len) l → Prop}
    (hP : ∀ l p (v : Fin (0 + 1) → Fin (l + 1)), P 0 (p.spatial v) ↔ P l p)
    (h : SSet.π₀.mk p = SSet.π₀.mk q) : P 0 p ↔ P 0 q := by
  let g : (((PBordFrGamma 3 3).obj m).obj (op K)) _⦋0⦌ → Prop := P 0
  exact (congrArg (SSet.π₀.lift g fun x₀ x₁ e => propext <|
    (congrArg g e.src_eq).symm.to_iff.trans <| (hP 1 e.edge _).trans <|
      (hP 1 e.edge _).symm.trans (congrArg g e.tgt_eq).to_iff) h).to_iff

end PathComponents

end HigherBord
