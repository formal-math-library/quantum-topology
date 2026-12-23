import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Lemmas.AdditionalLemmas.StrictLoops.Cone
import Canon.Lemmas.FoundationalLemmas.StrictSpectrum.FixedPoint
import Canon.Lemmas.HomotopyGroup.LoopCurry
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Canon.Topology.Category.DeltaGenerated.Quillen.Deform

/-!
# Infinite loop sequences with given homotopy groups

Let `X₀, X₁, …` be based Hausdorff spaces with maps `Xₙ → ΩXₙ₊₁` that are bijective on the homotopy
groups of positive degree. There is an infinite loop sequence `Y`, with homeomorphisms
`Yₙ ≅ ΩYₙ₊₁`, whose spaces have the homotopy groups of the `Xₙ`: products with cones turn the maps
into closed embeddings, and the iterated loop spaces are then united.

## Main definitions

* `AdditionalLemmas.StrictLoops.LoopTower`: the spaces `Xₙ` and the maps `Xₙ → ΩXₙ₊₁`.
* `AdditionalLemmas.StrictLoops.LoopTower.sequence`: the infinite loop sequence.

## Main results

* `AdditionalLemmas.StrictLoops.LoopTower.nonempty_mulEquiv`: its homotopy groups.
-/

noncomputable section

universe u v

open scoped unitInterval Topology Topology.Homotopy
open Topology Set DeltaGeneratedQuillen
open FoundationalLemmas.StrictSpectrum

namespace AdditionalLemmas.StrictLoops

section PiBijective

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {a : A} {b : B} {c : C}

/-- A based map is bijective on the homotopy groups of positive degree. -/
def PiBijective (f : C(A, B)) (h : f a = b) : Prop :=
  ∀ k, Function.Bijective (piMap f h (k + 1))

theorem PiBijective.comp {f : C(A, B)} {h : f a = b} {g : C(B, C)} {h' : g b = c}
    (hf : PiBijective f h) (hg : PiBijective g h') (e : g.comp f a = c) :
    PiBijective (g.comp f) e := fun k => by
  rw [← piMap_comp f g h h']
  exact (hg k).comp (hf k)

theorem PiBijective.of_comp {f : C(A, B)} {h : f a = b} {g : C(B, C)} {h' : g b = c}
    {e : g.comp f a = c} (hgf : PiBijective (g.comp f) e) (hg : PiBijective g h') :
    PiBijective f h := fun k => by
  have := hgf k
  rw [← piMap_comp f g h h'] at this
  exact (hg k).of_comp_iff' _ |>.1 this

/-- The isomorphism of homotopy groups of a based map that is bijective on them. -/
def PiBijective.mulEquiv {f : C(A, B)} {h : f a = b} (hf : PiBijective f h) (k : ℕ) :
    π_ (k + 1) A a ≃* π_ (k + 1) B b :=
  MulEquiv.ofBijective (MonoidHom.mk' (piMap f h (k + 1)) (piMap_mul f h k)) (hf k)

end PiBijective

/-- The map of loop spaces of a based map. -/
def loopMapC {A B : Based.{u}} (f : C(A.carrier, B.carrier)) (hf : f A.base = B.base) :
    C(A.loops.carrier, B.loops.carrier) :=
  ⟨loopsMap f hf, continuous_induced_rng.2
    ((ContinuousMap.continuous_postcomp f).comp continuous_induced_dom)⟩

theorem loopMapC_base {A B : Based.{u}} (f : C(A.carrier, B.carrier)) (hf : f A.base = B.base) :
    loopMapC f hf A.loops.base = B.loops.base :=
  Path.ext (funext fun _ => hf)

/-- Looping keeps the bijectivity on homotopy groups. -/
theorem PiBijective.loops {A B : Based.{u}} {f : C(A.carrier, B.carrier)} {hf : f A.base = B.base}
    (h : PiBijective f hf) : PiBijective (loopMapC f hf) (loopMapC_base f hf) := fun k => by
  let e (Z : Based.{u}) : π_ (k + 1) Z.loops.carrier Z.loops.base ≃* π_ (k + 2) Z.carrier Z.base :=
    HomotopyGroup.loopsEquiv (k + 1)
  have hn : (e B) ∘ piMap (loopMapC f hf) (loopMapC_base f hf) (k + 1) =
      piMap f hf (k + 2) ∘ (e A) := by
    funext x
    induction x using Quotient.inductionOn with | _ γ
    rfl
  refine ((e B).bijective.of_comp_iff' _).1 ?_
  rw [hn]
  exact (h (k + 1)).comp (e A).bijective

section Inclusion

variable (X : InclusionPrespectrum.{u})
  (hX : ∀ n, PiBijective (X.adj n).1 (X.adj n).2.2)

include hX in
theorem piBijective_incl : ∀ k n, PiBijective (incl X k n).1 (incl X k n).2.2
  | 0, n => hX n
  | k + 1, n => (piBijective_incl k (n + 1)).loops

/-- The map from a stage to a later one. -/
def trC {k l : ℕ} (h : k ≤ l) (n : ℕ) : C((stage X k n).carrier, (stage X l n).carrier) :=
  ⟨tr X h n, (tr_spec X h n).1.continuous⟩

theorem trC_base {k l : ℕ} (h : k ≤ l) (n : ℕ) :
    trC X h n (stage X k n).base = (stage X l n).base :=
  (tr_spec X h n).2

include hX in
theorem piBijective_trC {k l : ℕ} (h : k ≤ l) (n : ℕ) :
    PiBijective (trC X h n) (trC_base X h n) := by
  intro j
  induction l, h using Nat.le_induction with
  | base =>
    have e : trC X le_rfl n = ContinuousMap.id (stage X k n).carrier :=
      ContinuousMap.ext fun x => tr_self X n x
    have hb : ContinuousMap.id _ (stage X k n).base = (stage X k n).base := rfl
    rw [piMap_congr e _ hb, piMap_id]
    exact Function.bijective_id
  | succ l h ih =>
    have e : trC X (h.trans l.le_succ) n = (incl X l n).1.comp (trC X h n) :=
      ContinuousMap.ext fun x => tr_succ X h _ n x
    have hb : ((incl X l n).1.comp (trC X h n)) (stage X k n).base = (stage X (l + 1) n).base :=
      e ▸ trC_base X (h.trans l.le_succ) n
    rw [piMap_congr e _ hb, ← piMap_comp _ _ (trC_base X h n) (incl X l n).2.2]
    exact (piBijective_incl X hX l n j).comp ih

/-- A map from a compact space to the union runs in one stage. -/
theorem exists_lift {K : Type v} [TopologicalSpace K] [CompactSpace K] {n : ℕ}
    (g : C(K, Colim X n)) :
    ∃ (k : ℕ) (g' : C(K, (stage X k n).carrier)), ∀ x, ι X k n (g' x) = g x := by
  obtain ⟨k, hk⟩ := exists_stage_of_isCompact X (isCompact_range g.continuous)
  choose p hp using fun x => hk (mem_range_self x)
  exact ⟨k, ⟨p, (isClosedEmbedding_ι X k n).isEmbedding.continuous_iff.2
    (by simpa [Function.comp_def, hp] using g.continuous)⟩, hp⟩

/-- The map of the first stage into the union. -/
def unionMap (n : ℕ) : C((X.level n).carrier, Colim X n) :=
  ⟨ι X 0 n, continuous_ι X 0 n⟩

include hX in
/-- The first stage has the homotopy groups of the union. -/
theorem piBijective_unionMap (n : ℕ) :
    PiBijective (a := (X.level n).base) (unionMap X n) (ι_base X 0 n) := by
  intro j
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with | _ p
    induction y using Quotient.inductionOn with | _ q
    obtain ⟨H⟩ := Quotient.exact hxy
    obtain ⟨k, H', hH'⟩ := exists_lift X H.toContinuousMap
    refine (piBijective_trC X hX k.zero_le n j).1 (Quotient.sound ⟨?_⟩)
    have hι := ι_injective X k n
    refine { toContinuousMap := H', map_zero_left := fun t => hι ?_, map_one_left := fun t => hι ?_,
             prop' := fun s t ht => hι ?_ }
    · exact (hH' _).trans ((H.apply_zero t).trans (ι_tr X k.zero_le n (p.1 t)).symm)
    · exact (hH' _).trans ((H.apply_one t).trans (ι_tr X k.zero_le n (q.1 t)).symm)
    · exact (hH' _).trans ((H.eq_fst s ht).trans (ι_tr X k.zero_le n (p.1 t)).symm)
  · intro y
    induction y using Quotient.inductionOn with | _ g
    obtain ⟨k, g', hg'⟩ := exists_lift X g.1
    have hb : ∀ t ∈ Cube.boundary (Fin (j + 1)), g' t = (stage X k n).base := fun t ht =>
      ι_injective X k n ((hg' t).trans ((g.2 t ht).trans (ι_base X k n).symm))
    obtain ⟨x, hx⟩ := (piBijective_trC X hX k.zero_le n j).2 ⟦⟨g', hb⟩⟧
    refine ⟨x, ?_⟩
    induction x using Quotient.inductionOn with | _ p
    obtain ⟨H⟩ := Quotient.exact hx
    refine Quotient.sound ⟨?_⟩
    refine { toFun := fun q => ι X k n (H q)
             continuous_toFun := (continuous_ι X k n).comp H.continuous
             map_zero_left := fun t => ?_, map_one_left := fun t => ?_, prop' := fun s t ht => ?_ }
    · exact (congrArg (ι X k n) (H.apply_zero t)).trans (ι_tr X k.zero_le n (p.1 t))
    · exact (congrArg (ι X k n) (H.apply_one t)).trans (hg' t)
    · exact (congrArg (ι X k n) (H.eq_fst s ht)).trans (ι_tr X k.zero_le n (p.1 t))

end Inclusion

/-- The infinite loop sequence of an inclusion prespectrum. -/
def sequenceOf (X : InclusionPrespectrum.{u}) : InfiniteLoopSequence.{u} where
  space := Colim X
  base := base X
  toLoop n := (isHomeomorph_toLoop X n).homeomorph
  toLoop_base n := Path.ext (funext fun t => adjFun_base X n t)

/-- Based Hausdorff spaces `Xₙ` with based maps `Xₙ → ΩXₙ₊₁`. -/
structure LoopTower : Type (u + 1) where
  /-- The spaces. -/
  space : ℕ → Based.{u}
  /-- The maps. -/
  adj : ∀ n, C((space n).carrier, (space (n + 1)).loops.carrier)
  adj_base : ∀ n, adj n (space n).base = (space (n + 1)).loops.base

namespace LoopTower

/-- The product of based Hausdorff spaces. -/
def prod (A B : Based.{u}) : Based.{u} :=
  ⟨A.carrier × B.carrier, (A.base, B.base)⟩

variable (X : LoopTower.{u})

/-- The contractible factors. -/
def pad : ℕ → Based.{u}
  | 0 => ⟨PUnit, PUnit.unit⟩
  | n + 1 => cone (prod (X.space n) (pad n))

/-- The spaces of the inclusion prespectrum. -/
def level (n : ℕ) : Based.{u} :=
  prod (X.space n) (X.pad n)

/-- The loop of a point. -/
def padLoop (n : ℕ) (p : (X.level n).carrier) :
    Path (X.level (n + 1)).base (X.level (n + 1)).base :=
  let γ : Path (X.space (n + 1)).base (X.space (n + 1)).base := X.adj n p.1
  { toFun := fun t => (γ t, conePoint (p, t * σ t))
    continuous_toFun := γ.continuous.prodMk (continuous_conePoint.comp (by fun_prop))
    source' := Prod.ext γ.source (conePoint_eq_base (Or.inr (zero_mul _)))
    target' := Prod.ext γ.target (conePoint_eq_base
      (Or.inr (by rw [unitInterval.symm_one, mul_zero]))) }

theorem continuous_padLoop (n : ℕ) : Continuous (X.padLoop n) := by
  refine Path.continuous_uncurry_iff.1 ?_
  have h : Continuous fun q : (X.level n).carrier × I =>
      (show Path (X.space (n + 1)).base (X.space (n + 1)).base from X.adj n q.1.1) q.2 :=
    Path.continuous_uncurry_iff.2 ((X.adj n).continuous.comp continuous_fst)
  exact h.prodMk (continuous_conePoint.comp (by fun_prop))

theorem isClosedEmbedding_padLoop (n : ℕ) :
    IsClosedEmbedding (X := (X.level n).carrier) (Y := (X.level (n + 1)).loops.carrier)
      (X.padLoop n) := by
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : m * σ m ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    norm_num [m, unitInterval.coe_symm_eq] at this
  let g : (X.level (n + 1)).loops.carrier → (cone (X.level n)).carrier := fun γ =>
    ((show Path (X.level (n + 1)).base (X.level (n + 1)).base from γ) m).2
  have hg : Continuous g := continuous_snd.comp
    (continuous_eval_const (F := Path (X.level (n + 1)).base (X.level (n + 1)).base) m)
  have hc : IsClosedEmbedding (g ∘ X.padLoop n) := isClosedEmbedding_conePoint hm
  have hp : IsProperMap (Y := (X.level (n + 1)).loops.carrier) (X.padLoop n) :=
    isProperMap_of_comp_of_t2 (X.continuous_padLoop n) hg hc.isProperMap
  exact .of_continuous_injective_isClosedMap hp.continuous hc.injective.of_comp hp.isClosedMap

/-- The inclusion prespectrum of the padded spaces. -/
def inclusion : InclusionPrespectrum.{u} where
  level := X.level
  adj n := ⟨⟨X.padLoop n, X.continuous_padLoop n⟩, X.isClosedEmbedding_padLoop n,
    Path.ext (funext fun t => Prod.ext
      (congrArg (fun γ : Path (X.space (n + 1)).base (X.space (n + 1)).base => γ t) (X.adj_base n))
      (conePoint_eq_base (Or.inl rfl)))⟩

/-- The contractible factors contract to their base points. -/
theorem exists_contraction : ∀ n, ∃ K : C((X.pad n).carrier × I, (X.pad n).carrier),
    (∀ x, K (x, 0) = x) ∧ (∀ x, K (x, 1) = (X.pad n).base) ∧
      ∀ s, K ((X.pad n).base, s) = (X.pad n).base
  | 0 => ⟨⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | _ + 1 => ⟨coneShrink _, coneShrink_zero, coneShrink_one, coneShrink_base⟩

/-- The projection from the padded space. -/
def proj (n : ℕ) : C((X.level n).carrier, (X.space n).carrier) :=
  ⟨Prod.fst, continuous_fst⟩

theorem piBijective_proj (n : ℕ) : PiBijective (a := (X.level n).base) (X.proj n) rfl := by
  obtain ⟨K, h0, h1, hb⟩ := X.exists_contraction n
  let f : C((X.space n).carrier, (X.level n).carrier) :=
    ⟨fun x => (x, (X.pad n).base), by exact continuous_id.prodMk continuous_const⟩
  have h := (bijective_of_deformation f (X.proj n) (fun _ => rfl)
    ⟨fun q => (q.1.1, K (q.1.2, q.2)), by
      exact (continuous_fst.comp continuous_fst).prodMk (K.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
    (fun b => Prod.ext rfl (h0 _)) (fun b => Prod.ext rfl (h1 _))
    (fun a t => Prod.ext rfl (hb t))).2
  intro k
  have e := piMap_comp f (X.proj n) (x := (X.space n).base) rfl rfl rfl (k + 1)
  have e' : piMap (X.proj n) (x := (X.level n).base) rfl (k + 1) ∘ piMap f rfl (k + 1) = id :=
    e.trans (piMap_id _ rfl _)
  exact ((h (k + 1) (X.space n).base).of_comp_iff _).1
    ((congrArg Function.Bijective e').mpr Function.bijective_id)

variable (hX : ∀ n, PiBijective (X.adj n) (X.adj_base n))

include hX in
theorem piBijective_adj (n : ℕ) :
    PiBijective (X.inclusion.adj n).1 (X.inclusion.adj n).2.2 := by
  have h : PiBijective ((loopMapC (X.proj (n + 1)) rfl).comp (X.inclusion.adj n).1)
      (a := (X.level n).base) (b := (X.space (n + 1)).loops.base) (X.adj_base n) :=
    (X.piBijective_proj n).comp (hX n) (X.adj_base n)
  exact h.of_comp (h' := loopMapC_base _ _) (X.piBijective_proj (n + 1)).loops

/-- The infinite loop sequence with the homotopy groups of the tower. -/
def sequence : InfiniteLoopSequence.{u} :=
  sequenceOf X.inclusion

include hX in
/-- **The homotopy groups of the infinite loop sequence.** -/
theorem nonempty_mulEquiv (n k : ℕ) :
    Nonempty (π_ (k + 1) (X.sequence.space n) (X.sequence.base n) ≃*
      π_ (k + 1) (X.space n).carrier (X.space n).base) :=
  ⟨((piBijective_unionMap X.inclusion (X.piBijective_adj hX) n).mulEquiv k).symm.trans
    ((X.piBijective_proj n).mulEquiv k)⟩

end LoopTower

end AdditionalLemmas.StrictLoops
