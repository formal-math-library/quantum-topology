/-
Smooth strata of a complex that is a manifold.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPartCover
import Canon.Lemmas.OrientedStratified.ClosedBord
import Canon.Lemmas.OrientedStratified.ExtremeStrata
import Canon.Lemmas.OrientedStratified.Proofs.CollaredExtension

/-!
# Smooth strata of a complex

A labelled complex with signs whose strata are topological manifolds of dimension at most three has
smooth strata with these orientations, also if they are given near the boundary.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.IsManifoldAt`: oriented charts at a point.
* `DefectTQFT.StratifiedComplex.exists_isOpenPart`: smooth strata of a manifold without boundary.
* `DefectTQFT.StratifiedComplex.exists_isOpenPart_of_collar`: smooth strata that extend those of a
  collar.
-/

open Set Filter Topology SignedModel OrientedStratified
open OrientedStratified.Stratification (mem_interiorPoints_fullSpace)
open scoped Manifold

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c d : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {U : Type}
  {f : U → P.Space}

/-- At the point `x` the complex and the stratum of `x` have oriented charts. -/
structure IsManifoldAt (P : StratifiedComplex L c) (d : ℕ) (x : P.Space) : Prop where
  exists_chart : ∃ e : OpenPartialHomeomorph P.Space (SignedModel (fullSpace d)),
    x ∈ e.source ∧ P.IsOriented id e
  exists_stratumChart : ∀ {j} (hx : x ∈ P.indexSet (j + c)),
    ∃ e : OpenPartialHomeomorph (P.indexSet (j + c)) (SignedModel (fullSpace j)),
      ⟨x, hx⟩ ∈ e.source ∧ P.IsOriented Subtype.val e

/-- A complex is a manifold at the points of its open parts without boundary. -/
theorem IsOpenPart.isManifoldAt {X : Type*} [TopologicalSpace X] {S : Stratification fullSpace d X}
    {l : X → Σ i, L i} {f : X → P.Space} (h : P.IsOpenPart S l f) (x : X) :
    P.IsManifoldAt d (f x) where
  exists_chart := by
    obtain ⟨e, he, hx⟩ := S.orientation.exists_mem_source x
    have : Nonempty X := ⟨x⟩
    let ψ := h.isOpenEmbedding.toOpenPartialHomeomorph f
    have hψ : ψ.symm (f x) = x := ψ.left_inv trivial
    exact ⟨ψ.symm ≫ₕ e, ⟨⟨x, trivial, rfl⟩, show ψ.symm (f x) ∈ e.source from hψ.symm ▸ hx⟩,
      (h.isOriented he).trans_left fun z hz => ψ.right_inv hz⟩
  exists_stratumChart {j} hx := by
    let y : S.stratum j := ⟨x, h.mem_stratum_iff.2 hx⟩
    obtain ⟨e, he, hy⟩ := (S.strataAtlas j).exists_mem_source y
    have : Nonempty (S.stratum j) := ⟨y⟩
    let ψ := (h.isPart j).isOpenEmbedding.toOpenPartialHomeomorph _
    have hψ : ψ.symm ⟨f x, hx⟩ = y := ψ.left_inv (x := y) trivial
    exact ⟨ψ.symm ≫ₕ e, ⟨⟨y, trivial, rfl⟩, show ψ.symm _ ∈ e.source from hψ.symm ▸ hy⟩,
      (h.isOriented_stratum he).trans_left fun z hz => congrArg Subtype.val (ψ.right_inv hz)⟩

/-- The points that `f` takes to strata of dimension at most `j`. -/
def filtration (f : U → P.Space) (j : ℕ) : Set U :=
  {x | ∃ y, P.labelAt (f x) = some y ∧ (y.1 : ℕ) ≤ j + c}

theorem monotone_filtration (f : U → P.Space) : Monotone (filtration f) :=
  fun _ _ hij _ ⟨y, hy, hyi⟩ => ⟨y, hy, hyi.trans (Nat.add_le_add_right hij c)⟩

theorem filtration_eq_univ (hd : d + c = n) (f : U → P.Space) : filtration f d = univ :=
  eq_univ_of_forall fun x =>
    let ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (f x).2.2.2.1)
    ⟨y, hy, hd ▸ y.1.is_le⟩

theorem mem_stratumOf_filtration {j : ℕ} {x : U} :
    x ∈ stratumOf (filtration f) j ↔ f x ∈ P.indexSet (j + c) := by
  constructor
  · rintro ⟨⟨y, hy, hyj⟩, h⟩
    refine ⟨y, hy, le_antisymm hyj (not_lt.1 fun hlt => ?_)⟩
    have h1 := P.card_le hy
    have h2 := (nonempty_of_mem_faces (f x).2.2.2.1).card_pos
    exact h (y.1 - c) (by omega) ⟨y, hy, by omega⟩
  · rintro ⟨y, hy, hyj⟩
    refine ⟨⟨y, hy, hyj.le⟩, fun i hi ⟨z, hz, hzi⟩ => ?_⟩
    obtain rfl := Option.some_inj.1 (hy.symm.trans hz)
    omega

variable [TopologicalSpace U]

theorem isPart_filtration (hf : IsOpenEmbedding f) (j : ℕ) :
    P.IsPart (j + c) fun y : stratumOf (filtration f) j => f y :=
  ⟨fun y => mem_stratumOf_filtration.1 y.2, (hf.restrictPreimage (P.indexSet (j + c))).comp
    (Homeomorph.setCongr (Set.ext fun x =>
      mem_stratumOf_filtration (f := f) (j := j) (x := x))).isOpenEmbedding⟩

/-- The oriented charts form atlases of an open part and of its strata. -/
theorem exists_atlases (hd : d + c = n) (hf : IsOpenEmbedding f)
    (h : ∀ u, P.IsManifoldAt d (f u)) :
    ∃ (a : MaximalAtlas (degreeGroupoid (fullSpace d)) U)
      (o : ∀ j, MaximalAtlas (degreeGroupoid (fullSpace j)) (stratumOf (filtration f) j)),
      (∀ e, e ∈ a.charts ↔ P.IsOriented f e) ∧ ∀ j e, e ∈ (o j).charts ↔
        P.IsOriented (fun y : stratumOf (filtration f) j => f y) e := by
  have ha (u : U) : ∃ e : OpenPartialHomeomorph U (SignedModel (fullSpace d)),
      u ∈ e.source ∧ P.IsOriented f e := by
    obtain ⟨e, he, heo⟩ := (h u).exists_chart
    have : Nonempty U := ⟨u⟩
    exact ⟨hf.toOpenPartialHomeomorph f ≫ₕ e, ⟨trivial, he⟩, heo.trans_left fun _ _ => rfl⟩
  have ho (j : ℕ) (u : stratumOf (filtration f) j) :
      ∃ e : OpenPartialHomeomorph (stratumOf (filtration f) j) (SignedModel (fullSpace j)),
        u ∈ e.source ∧ P.IsOriented (fun y : stratumOf (filtration f) j => f y) e := by
    obtain ⟨e, he, heo⟩ := (h u).exists_stratumChart (mem_stratumOf_filtration.1 u.2)
    have : Nonempty (stratumOf (filtration f) j) := ⟨u⟩
    exact ⟨(isPart_filtration hf j).isOpenEmbedding.toOpenPartialHomeomorph _ ≫ₕ e, ⟨trivial, he⟩,
      heo.trans_left fun _ _ => rfl⟩
  exact ⟨orientedAtlas (P := P.underlying) hd.symm (isPart_underlying hf) fun u =>
      (ha u).imp fun e he => ⟨he.1, (isOriented_underlying_iff hd).2 he.2⟩,
    fun j => orientedAtlas rfl (isPart_filtration hf j) (ho j),
    fun e => (mem_orientedAtlas _ _ _).trans (isOriented_underlying_iff hd),
    fun j e => mem_orientedAtlas _ _ _⟩

theorem IsOpenPart.mem_skeleton_iff {C : ∀ j, Set (Fin j → ℝ)} {S : Stratification C d U}
    {l : U → Σ i, L i} (h : P.IsOpenPart S l f) {j : ℕ} {x : U} :
    x ∈ S.skeleton j ↔ x ∈ filtration f j := by
  obtain ⟨i, hi, hx⟩ := h.mem_stratum x
  refine ⟨fun hj => ⟨l x, h.labelAt_eq x, ?_⟩, fun ⟨y, hy, hyj⟩ => ?_⟩
  · rw [← hi]
    exact Nat.add_le_add_right (not_lt.1 fun hji => hx.2 j hji hj) c
  · obtain rfl := Option.some_inj.1 (hy.symm.trans (h.labelAt_eq x))
    exact S.monotone (by omega) hx.1

/-- Smooth structures on the strata make an open part a stratified manifold. -/
theorem isOpenPart_of_atlases (hd : d + c = n) (hf : IsOpenEmbedding f) [T2Space U]
    [SecondCountableTopology U] {l : U → Σ i, L i} (hl : ∀ u, P.labelAt (f u) = some (l u))
    {a : MaximalAtlas (degreeGroupoid (fullSpace d)) U} (ha : ∀ e ∈ a.charts, P.IsOriented f e)
    {s : ∀ j, MaximalAtlas (smoothGroupoid (fullSpace j)) (stratumOf (filtration f) j)}
    (hs : ∀ j, ∀ e ∈ (s j).topological.charts,
      P.IsOriented (fun y : stratumOf (filtration f) j => f y) e) :
    P.IsOpenPart ⟨filtration f, monotone_filtration f, filtration_eq_univ hd f, a, s, .inl rfl⟩ l
      f where
  isOpenEmbedding := hf
  labelAt_eq := hl
  mem_stratum u := by
    have h1 := P.card_le (hl u)
    have h2 := (nonempty_of_mem_faces (f u).2.2.2.1).card_pos
    exact ⟨(l u).1 - c, by omega, mem_stratumOf_filtration.2 ⟨l u, hl u, by omega⟩⟩
  isOriented := ha _
  isOriented_stratum he := hs _ _ (MaximalAtlas.subset_topological _ he)

/-- **Smooth strata.**  An open part of a complex that is a manifold of dimension at most three with
oriented topological strata is a manifold with smooth strata. -/
theorem exists_isOpenPart (hd : d + c = n) (h3 : d ≤ 3) (hf : IsOpenEmbedding f)
    (h : ∀ u, P.IsManifoldAt d (f u)) {l : U → Σ i, L i}
    (hl : ∀ u, P.labelAt (f u) = some (l u)) :
    ∃ S : Stratification fullSpace d U, P.IsOpenPart S l f := by
  have := hf.isEmbedding.t2Space
  have := hf.isEmbedding.secondCountableTopology
  obtain ⟨a, o, ha, ho⟩ := exists_atlases hd hf h
  obtain ⟨s, hs, -⟩ := Stratification.exists_strataAtlas h3 (monotone_filtration f)
    (filtration_eq_univ hd f) a o (Stratification.empty.{0} d) (f := PEmpty.elim)
    (.of_isEmpty _) (fun _ y => y.elim) (fun y => y.elim) (fun {_ y} => y.elim) fun _ y => y.1.elim
  exact ⟨_, isOpenPart_of_atlases hd hf hl (fun e => (ha e).1) fun j e he => (ho j e).1 (hs j ▸ he)⟩

/-- **Smooth strata with given collars.**  Let a complex of dimension at most three be a manifold
with oriented topological strata on the open set `W`, and let its other points lie in an open part
that is a manifold with boundary `E`, the interior `V` of which lies in `W`.  Then the complex is a
manifold with boundary and smooth strata that are those of `E` there and are neat. -/
theorem exists_isOpenPart_of_collar {P : StratifiedComplex L 0} (hn : n ≤ 3) {W : Set P.Space}
    (hW : IsOpen W) (h : ∀ x ∈ W, P.IsManifoldAt n x) {l : P.Space → Σ i, L i}
    (hl : ∀ x, P.labelAt x = some (l x)) {V E : Type} [TopologicalSpace V] [TopologicalSpace E]
    {T₀ : Stratification fullSpace n V} {T : Stratification halfSpace n E} {k : V → E}
    (hk : Function.Injective k) (hkT : ∀ v, T₀.toHalf.IsOrientedIsoAt T k v) {g : E → P.Space}
    (hg : P.IsOpenPart T (l ∘ g) g) (hgW : ∀ p, g p ∈ W ↔ p ∈ range k)
    (hcov : ∀ x, x ∈ W ∨ x ∈ range g) :
    ∃ R : Stratification halfSpace n P.Space, P.IsOpenPart R l id ∧
      (∀ x ∈ W, x ∈ R.interior ∧ R.NeatAt x) ∧ ∀ p, T.IsOrientedIsoAt R g p := by
  have hi : IsOpenEmbedding (Subtype.val : W → P.Space) := hW.isOpenEmbedding_subtypeVal
  have h₀ : P.IsOpenPart T₀ (l ∘ g ∘ k) (g ∘ k) := isOpenPart_toHalf_iff.1 (hg.comp hk hkT)
  obtain ⟨a, o, ha, ho⟩ := exists_atlases rfl hi fun u => h u u.2
  let φ (v : V) : W := ⟨g (k v), (hgW _).2 ⟨v, rfl⟩⟩
  have hφ : IsOpenEmbedding φ := .of_comp _ hi h₀.isOpenEmbedding
  have hst {j v} (hv : v ∈ T₀.stratum j) : φ v ∈ stratumOf (filtration Subtype.val) j :=
    mem_stratumOf_filtration.2 (h₀.mem_stratum_iff.1 hv)
  have hga (v : V) : T₀.orientation.IsIsoAt a φ v :=
    isIsoAt_of_isOriented_of_add_eq rfl h₀.isOpenEmbedding
      (fun v => (T₀.orientation.exists_mem_source v).imp fun _ he =>
        ⟨he.1, he.2, h₀.isOriented he.1⟩)
      (fun u => (a.exists_mem_source u).imp fun e he => ⟨he.1, he.2, (ha e).1 he.1⟩) hφ
      (fun _ => rfl) (fun _ => iff_of_true (mem_interiorPoints_fullSpace _ _)
        (mem_interiorPoints_fullSpace _ _)) v
  have hgo (j : ℕ) (v : T₀.stratum j) :
      (T₀.strataAtlas j).topological.IsIsoAt (o j) (fun v => ⟨φ v, hst v.2⟩) v := by
    let ψ (v : T₀.stratum j) : stratumOf (filtration (Subtype.val : W → P.Space)) j :=
      ⟨φ v, hst v.2⟩
    have hψ : IsOpenEmbedding ψ :=
      .of_comp ψ (isPart_filtration hi j).isOpenEmbedding (h₀.isPart j).isOpenEmbedding
    exact isIsoAt_of_isOriented (h₀.isPart j)
      (fun v => ((T₀.strataAtlas j).exists_mem_source v).imp fun _ he =>
        ⟨MaximalAtlas.subset_topological _ he.1, he.2, h₀.isOriented_stratum he.1⟩)
      (fun u => ((o j).exists_mem_source u).imp fun e he => ⟨he.1, he.2, (ho j e).1 he.1⟩) hψ
      (fun _ => rfl) (fun _ => iff_of_true (mem_interiorPoints_fullSpace _ _)
        (mem_interiorPoints_fullSpace _ _)) v
  obtain ⟨s, S, R, hS, hs, hRi, hRg⟩ := Stratification.exists_of_collar hn
    (monotone_filtration Subtype.val) (filtration_eq_univ rfl Subtype.val) a o T₀ T hk hkT hi
    hg.isOpenEmbedding (fun x => (hcov x).imp_left fun hx => ⟨⟨x, hx⟩, rfl⟩)
    (fun p ⟨u, hu⟩ => (hgW p).1 (hu ▸ u.2)) (g := φ) (fun _ => rfl)
    (fun j v => h₀.mem_skeleton_iff.symm) hga hst hgo
  have hSo : P.IsOpenPart S (l ∘ Subtype.val) Subtype.val := hS ▸ isOpenPart_of_atlases rfl hi
    (fun u => hl u) (fun e => (ha e).1) fun j e he => (ho j e).1 (hs j ▸ he)
  let T' : ∀ b, Stratification halfSpace n (twoSpaces W E b) := fun
    | false => S.toHalf
    | true => T
  let g' : ∀ b, twoSpaces W E b → P.Space := fun
    | false => Subtype.val
    | true => g
  exact ⟨R, .of_cover (T := T') (g := g') .id (fun x => (hcov x).elim
    (fun hx => ⟨false, ⟨x, hx⟩, rfl⟩) fun ⟨p, hp⟩ => ⟨true, p, hp⟩) (fun
      | false => hRi
      | true => hRg) fun
      | false => isOpenPart_toHalf_iff.2 hSo
      | true => hg, fun x hx => ⟨(Stratification.mem_interior_iff_of_isOrientedIsoAt
        (hRi ⟨x, hx⟩)).2 (Stratification.mem_interior_toHalf S _),
          (Stratification.neatAt_iff_of_isOrientedIsoAt (hRi ⟨x, hx⟩)).2 (S.neatAt_toHalf _)⟩, hRg⟩

end DefectTQFT.StratifiedComplex
